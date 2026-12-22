module

public import PCTSP.RuntimeProjectedLoopSpecV13
public import PCTSP.ProjectedForestV13

@[expose] public section

/-! Perturbation and one-pass binary decoding on masks. Edge labels
give injective bit positions even with parallel edges. -/
namespace PCTSP.RuntimeProjected
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDirection (Params paramsEnc)
open ProjectedBoxV12
set_option maxHeartbeats 230000
set_option linter.unusedSectionVars false

open RuntimeDiscountedOptimize (costScale costScale_time withForest withForest_time)

def factor (a : Params) : ℚ := ((2^edges a : ℕ) : ℚ) * costScale a
def pertEdge (a : Params) (i : ℕ) : ℚ :=
  factor a * a.1.2.2.1.getD i 0 + if a.1.2.1.getD i false then 0 else ((2^i : ℕ) : ℚ)
def perturb (a : Params) : Params :=
  RuntimeStrong.replaceWeights a ((List.range (edges a)).map (pertEdge a),
    a.1.2.2.2.map (fun q => factor a * q))

abbrev extEnc := encProd paramsEnc encNat
abbrev fillEnc := encProd paramsEnc maskEnc

def exterior (a : Params) (q : ℕ) : Mask :=
  (List.range (edges a)).map (fun i =>
    !(a.1.2.1.getD i false) && (q % 2^edges a).testBit i)

def restoreAt (a : Params) (O : Mask) (i : ℕ) : Bool :=
  let S := RuntimeRestore.edgeSide a.2.1 a.1.2.1 i
  a.1.2.1.getD i false &&
    !(decide (maskCount (maskAnd O (cutMask a.2.1 S)) % 2 = maskCount (maskAnd a.1.1 S) % 2))

def fill (a : Params) (O : Mask) : Mask :=
  maskOr O ((List.range (edges a)).map (restoreAt a O))
def decode (a : Params) (q : ℕ) : Mask := fill a (exterior a q)

def protectedSolve (f : Oracle) (a : Params) : Mask := decode a (value f (perturb a))
def optimize (f : Oracle) (a : Params) : RuntimeStrong.Result :=
  (true,protectedSolve f (withForest a))

theorem factor_time : ComputableInPolyTime factor paramsEnc encRat :=
  rat_mul' (rat_natCast.comp (binary_pow' (const 2) edges_time)) (rat_natCast.comp costScale_time)
theorem pertEdge_time : ComputableInPolyTime (fun x : Params × ℕ => pertEdge x.1 x.2)
    (encProd paramsEnc encUnary) encRat := by
  let x := id' (encIn := encProd paramsEnc encUnary)
  let c := listGetDWithInput x.fst'.fst'.snd'.snd'.fst' x.snd' 0
  let d := listGetDWithInput x.fst'.fst'.snd'.fst' x.snd' false
  exact rat_add' (rat_mul' (factor_time.comp x.fst') c)
    (d.ite (const 0) (rat_natCast.comp (binary_pow' (const 2) x.snd')))
theorem perturb_time : ComputableInPolyTime perturb paramsEnc paramsEnc := by
  let x := id' (encIn := paramsEnc)
  let l := listTabulate (g := pertEdge) edges_time pertEdge_time
  let w := mapWithInput (f := fun a q => factor a * q) x.fst'.snd'.snd'.snd'
    (rat_mul' (factor_time.comp (fst paramsEnc encRat)) (snd _ _))
  exact RuntimeStrong.replaceWeights_time.comp (x.prod (l.prod w))

theorem exterior_time : ComputableInPolyTime (fun x : Params × ℕ => exterior x.1 x.2)
    extEnc maskEnc := by
  let x := id' (encIn := encProd extEnc encUnary)
  let d := listGetDWithInput x.fst'.fst'.fst'.snd'.fst' x.snd' false
  let b := binary_pow' (const 2) (edges_time.comp x.fst'.fst')
  let t := binary_testBit (binary_mod' x.fst'.snd' b) x.snd'
  exact listTabulate (g := fun (y : Params × ℕ) i =>
    !(y.1.1.2.1.getD i false) && (y.2 % 2^edges y.1).testBit i)
    (edges_time.comp (fst paramsEnc encNat)) (bool_and.comp ((bool_not.comp d).prod t))

theorem restoreAt_time : ComputableInPolyTime
    (fun x : (Params × Mask) × ℕ => restoreAt x.1.1 x.1.2 x.2)
    (encProd fillEnc encUnary) encBool := by
  let x := id' (encIn := encProd fillEnc encUnary)
  let a := x.fst'.fst'
  let d := a.fst'.snd'.fst'
  let G := a.snd'.fst'
  let S := RuntimeRestore.edgeSide_time.comp ((G.prod d).prod x.snd')
  let cut := cutMask_time.comp (G.prod S)
  let h := maskCount_time.comp (maskAnd_time.comp (x.fst'.snd'.prod cut))
  let t := maskCount_time.comp (maskAnd_time.comp (a.fst'.fst'.prod S))
  let eq := (unary_mod' h (const 2)).decide_eq' (unary_mod' t (const 2))
  exact bool_and.comp ((listGetDWithInput d x.snd' false).prod (bool_not.comp eq))

theorem fill_time : ComputableInPolyTime (fun x : Params × Mask => fill x.1 x.2)
    fillEnc maskEnc := by
  let x := id' (encIn := fillEnc)
  let h := listTabulate (g := fun (p : Params × Mask) i => restoreAt p.1 p.2 i)
    (edges_time.comp x.fst') restoreAt_time
  exact maskOr_time.comp (x.snd'.prod h)

theorem decode_time : ComputableInPolyTime (fun x : Params × ℕ => decode x.1 x.2)
    extEnc maskEnc := by
  let h := fill_time.comp ((fst paramsEnc encNat).prod exterior_time)
  exact h.of_enc_eq (by intro x; rfl)
variable {f : Oracle}
theorem protectedSolve_time (hf : Timed f) : Timed (protectedSolve f) := by
  let h := decode_time.comp ((id' (encIn := paramsEnc)).prod ((value_time hf).comp perturb_time))
  exact h.of_enc_eq (by intro x; rfl)

theorem optimize_time (hf : Timed f) :
    ComputableInPolyTime (optimize f) paramsEnc RuntimeStrong.resultEnc := by
  let h := (const (encOut := encBool) true).prod ((protectedSolve_time hf).comp withForest_time)
  exact h.of_enc_eq (by intro x; rfl)

end PCTSP.RuntimeProjected
