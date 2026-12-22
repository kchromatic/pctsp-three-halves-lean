module

public import PCTSP.FrankTardosLoopV11
public import PCTSP.RationalEllipsoidCoreV12

@[expose] public section

/-! Common-denominator representation and executable integer update from the
internal appendix of the v12 manuscript. All indices/dimensions are unary,
the stored entries and scales are binary, and even malformed lists are handled
by padding/truncating to the declared dimension. -/
namespace PCTSP.RuntimeRationalFeasV12
open Turing.MultiTapeTM ComputableInPolyTime
open RationalEllipsoid (H Q)
open scoped BigOperators
set_option maxHeartbeats 1500000

abbrev RawVec := List ℤ
abbrev RawMat := List RawVec
abbrev Point := ℕ × RawVec
abbrev State := Point × RawMat
abbrev vecEnc := encList encIntBin
abbrev matEnc := encList vecEnc
abbrev pointEnc := encProd encNat vecEnc
abbrev stateEnc := encProd pointEnc matEnc

def tab (m : ℕ) (g : ℕ → ℤ) : RawVec := (List.range m).map g
def matTab (m : ℕ) (g : ℕ → ℕ → ℤ) : RawMat :=
  (List.range m).map fun i => tab m (g i)
def ent (P : RawMat) (i j : ℕ) : ℤ := (P.getD i []).getD j 0

def rawInitial (m : ℕ) : State :=
  ((1,tab m fun _ => 0), matTab m fun i j => if i = j then (2*m : ℕ) else 0)

def dotRaw (m : ℕ) (v w : RawVec) : ℤ :=
  (tab m fun i => v.getD i 0 * w.getD i 0).sum
def mulVec (m : ℕ) (P : RawMat) (v : RawVec) : RawVec :=
  tab m fun i => dotRaw m (P.getD i []) v
def transMulVec (m : ℕ) (P : RawMat) (v : RawVec) : RawVec :=
  tab m fun i => dotRaw m (tab m fun j => ent P j i) v
def F (m : ℕ) : ℕ := H m^3 * Q m^2

-- Clamp is redundant on a nonzero normal after the infinity-norm test;
-- this definition nevertheless gives a uniform bound without promises.
def truncMag (m B : ℕ) (z : ℤ) : ℕ := min (H m) (H m * z.natAbs / B)
def trunc (m B : ℕ) (z : ℤ) : ℤ :=
  if z < 0 then -(truncMag m B z : ℤ) else truncMag m B z
def rawU (m : ℕ) (b : RawVec) : RawVec :=
  tab m fun i => trunc m (FrankTardos.rawNorm b) (b.getD i 0)

def rawStep (m : ℕ) (h : RawVec) (s : State) : State :=
  let u := rawU m (transMulVec m s.2 h)
  let Pu := mulVec m s.2 u
  ((F m * s.1.1,
    tab m fun i => (F m:ℤ)*s.1.2.getD i 0 - (4*H m^2*Q m:ℕ)*Pu.getD i 0),
    matTab m fun i j => (H m^2+16:ℕ) *
      ((H m*Q m^2:ℕ)*ent s.2 i j - Pu.getD i 0*u.getD j 0))

-- Machine combinators.
theorem tab_time {α : Type} {a : α ↪ List Bool} {m : α → ℕ} {g : α → ℕ → ℤ}
    (hm : ComputableInPolyTime m a encUnary)
    (hg : ComputableInPolyTime (fun x : α × ℕ => g x.1 x.2) (encProd a encUnary) encIntBin) :
    ComputableInPolyTime (fun x => tab (m x) (g x)) a vecEnc := listTabulate hm hg

theorem matTab_time {α : Type} {a : α ↪ List Bool} {m : α → ℕ} {g : α → ℕ → ℕ → ℤ}
    (hm : ComputableInPolyTime m a encUnary)
    (hg : ComputableInPolyTime (fun x : (α × ℕ) × ℕ => g x.1.1 x.1.2 x.2)
      (encProd (encProd a encUnary) encUnary) encIntBin) :
    ComputableInPolyTime (fun x => matTab (m x) (g x)) a matEnc :=
  listTabulate hm (tab_time (hm.comp (fst _ _)) hg)

theorem ent_time {α : Type} {a : α ↪ List Bool} {P : α → RawMat} {i j : α → ℕ}
    (hP : ComputableInPolyTime P a matEnc)
    (hi : ComputableInPolyTime i a encUnary) (hj : ComputableInPolyTime j a encUnary) :
    ComputableInPolyTime (fun x => ent (P x) (i x) (j x)) a encIntBin :=
  listGetDWithInput (listGetDWithInput hP hi []) hj 0

theorem H_time : ComputableInPolyTime H encUnary encNat := by
  exact binary_mul' (const 64) (binary_pow' unary_to_binary (const 3))
theorem Q_time : ComputableInPolyTime Q encUnary encNat :=
  binary_mul' unary_to_binary H_time
theorem F_time : ComputableInPolyTime F encUnary encNat :=
  binary_mul' (binary_pow' H_time (const 3)) (binary_pow' Q_time (const 2))
theorem centerCoef_time : ComputableInPolyTime (fun m => 4*H m^2*Q m) encUnary encNat :=
  binary_mul' (binary_mul' (const 4) (binary_pow' H_time (const 2))) Q_time
theorem shapeCoef_time : ComputableInPolyTime (fun m => H m^2+16) encUnary encNat :=
  binary_add' (binary_pow' H_time (const 2)) (const 16)
theorem shapeDiag_time : ComputableInPolyTime (fun m => H m*Q m^2) encUnary encNat :=
  binary_mul' H_time (binary_pow' Q_time (const 2))

theorem rawInitial_time : ComputableInPolyTime rawInitial encUnary stateEnc := by
  apply ( (const 1).prod (tab_time id' (const 0)) ).prod ?_
  apply matTab_time id'
  let x := id' (encIn := encProd (encProd encUnary encUnary) encUnary)
  exact (x.fst'.snd'.decide_eq' x.snd').ite_decide
    (intBin_natCast.comp (binary_mul' (const 2) (unary_to_binary.comp x.fst'.fst'))) (const 0)

theorem dotRaw_time {α : Type} {a : α ↪ List Bool} {m : α → ℕ} {v w : α → RawVec}
    (hm : ComputableInPolyTime m a encUnary)
    (hv : ComputableInPolyTime v a vecEnc) (hw : ComputableInPolyTime w a vecEnc) :
    ComputableInPolyTime (fun x => dotRaw (m x) (v x) (w x)) a encIntBin :=
  intBin_sum.comp (tab_time hm (intBin_mul'
    (listGetDWithInput (hv.comp (fst _ _)) (snd _ _) 0)
    (listGetDWithInput (hw.comp (fst _ _)) (snd _ _) 0)))

theorem mulVec_time {α : Type} {a : α ↪ List Bool} {m : α → ℕ} {P : α → RawMat} {v : α → RawVec}
    (hm : ComputableInPolyTime m a encUnary)
    (hP : ComputableInPolyTime P a matEnc) (hv : ComputableInPolyTime v a vecEnc) :
    ComputableInPolyTime (fun x => mulVec (m x) (P x) (v x)) a vecEnc :=
  tab_time hm (dotRaw_time (hm.comp (fst _ _))
    (listGetDWithInput (hP.comp (fst _ _)) (snd _ _) []) (hv.comp (fst _ _)))

theorem transMulVec_time {α : Type} {a : α ↪ List Bool} {m : α → ℕ} {P : α → RawMat} {v : α → RawVec}
    (hm : ComputableInPolyTime m a encUnary)
    (hP : ComputableInPolyTime P a matEnc) (hv : ComputableInPolyTime v a vecEnc) :
    ComputableInPolyTime (fun x => transMulVec (m x) (P x) (v x)) a vecEnc := by
  apply tab_time hm
  let f := fst a encUnary
  exact dotRaw_time (hm.comp f)
    (tab_time (hm.comp f) (ent_time (hP.comp (f.comp (fst _ _))) (snd _ _) ((snd a encUnary).comp (fst _ _))))
    (hv.comp f)

theorem trunc_time {α : Type} {a : α ↪ List Bool} {m B : α → ℕ} {z : α → ℤ}
    (hm : ComputableInPolyTime m a encUnary)
    (hB : ComputableInPolyTime B a encNat) (hz : ComputableInPolyTime z a encIntBin) :
    ComputableInPolyTime (fun x => trunc (m x) (B x) (z x)) a encIntBin := by
  let Ht := H_time.comp hm
  let mg := intBin_natCast.comp (binary_min' Ht (binary_div' (binary_mul' Ht (intBin_natAbs.comp hz)) hB))
  exact (intBin_lt' hz (const 0)).ite_decide (intBin_neg.comp mg) mg

theorem rawU_time {α : Type} {a : α ↪ List Bool} {m : α → ℕ} {b : α → RawVec}
    (hm : ComputableInPolyTime m a encUnary) (hb : ComputableInPolyTime b a vecEnc) :
    ComputableInPolyTime (fun x => rawU (m x) (b x)) a vecEnc :=
  tab_time hm (trunc_time (hm.comp (fst _ _)) (FrankTardos.rawNorm_time.comp (hb.comp (fst _ _)))
    (listGetDWithInput (hb.comp (fst _ _)) (snd _ _) 0))

abbrev stepEnc := encProd encUnary (encProd vecEnc stateEnc)

theorem rawStep_time : ComputableInPolyTime
    (fun x : ℕ × RawVec × State => rawStep x.1 x.2.1 x.2.2) stepEnc stateEnc := by
  let x := id' (encIn := stepEnc)
  let m := x.fst'
  let h := x.snd'.fst'
  let s := x.snd'.snd'
  let u := rawU_time m (transMulVec_time m s.snd' h)
  let Pu := mulVec_time m s.snd' u
  have tS := binary_mul' (F_time.comp m) s.fst'.fst'
  have tC : ComputableInPolyTime (fun z : (ℕ × RawVec × State) × ℕ =>
    (F z.1.1:ℤ)*z.1.2.2.1.2.getD z.2 0 -
      (4*H z.1.1^2*Q z.1.1:ℕ)*(mulVec z.1.1 z.1.2.2.2
        (rawU z.1.1 (transMulVec z.1.1 z.1.2.2.2 z.1.2.1))).getD z.2 0)
      (encProd stepEnc encUnary) encIntBin :=
    intBin_sub' (intBin_mul' (intBin_natCast.comp (F_time.comp (m.comp (fst _ _))))
      (listGetDWithInput (s.fst'.snd'.comp (fst _ _)) (snd _ _) 0))
      (intBin_mul' (intBin_natCast.comp (centerCoef_time.comp (m.comp (fst _ _))))
        (listGetDWithInput (Pu.comp (fst _ _)) (snd _ _) 0))
  have tP : ComputableInPolyTime (fun z : ((ℕ × RawVec × State) × ℕ) × ℕ =>
    (H z.1.1.1^2+16:ℕ)*((H z.1.1.1*Q z.1.1.1^2:ℕ)*ent z.1.1.2.2.2 z.1.2 z.2 -
      (mulVec z.1.1.1 z.1.1.2.2.2 (rawU z.1.1.1 (transMulVec z.1.1.1 z.1.1.2.2.2 z.1.1.2.1))).getD z.1.2 0 *
      (rawU z.1.1.1 (transMulVec z.1.1.1 z.1.1.2.2.2 z.1.1.2.1)).getD z.2 0))
      (encProd (encProd stepEnc encUnary) encUnary) encIntBin := by
    let y := id' (encIn := encProd (encProd stepEnc encUnary) encUnary)
    let k := y.fst'.fst'
    exact intBin_mul' (intBin_natCast.comp (shapeCoef_time.comp (m.comp k)))
      (intBin_sub' (intBin_mul' (intBin_natCast.comp (shapeDiag_time.comp (m.comp k)))
        (ent_time (s.snd'.comp k) y.fst'.snd' y.snd'))
        (intBin_mul' (listGetDWithInput (Pu.comp k) y.fst'.snd' 0)
          (listGetDWithInput (u.comp k) y.snd' 0)))
  exact (tS.prod (tab_time m tC)).prod (matTab_time m tP)

end PCTSP.RuntimeRationalFeasV12
