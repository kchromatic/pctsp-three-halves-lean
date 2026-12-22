module

public import PCTSP.RuntimeCompactTapeBridgeV9
public import PCTSP.RuntimeRestorePruneV9

@[expose] public section

/-! Native selection of a maximal light block partition, the heavy-cut
tariff, one compact linear join, forest restoration, and odd-cut deletion. -/
namespace PCTSP.RuntimeDirection
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
set_option maxHeartbeats 900000

abbrev Aux := Mask × (Mask × (List ℚ × List ℚ))
abbrev auxEnc := encProd maskEnc (encProd maskEnc (encProd ratListEnc ratListEnc))
abbrev GraphData := Net × List Mask
abbrev graphDataEnc := encProd netEnc (encList maskEnc)
abbrev Params := Aux × GraphData
abbrev paramsEnc := encProd auxEnc graphDataEnc
abbrev Input := Params × List ℚ
abbrev inputEnc := encProd paramsEnc ratListEnc

def light (p : Input) (C : Mask) : Bool := decide (cutMass p.1.2.1 C p.2 ≤ 2)
def lights (p : Input) : List Mask := p.1.2.2.filter (light p)
def maximal (Ls : List Mask) (A : Mask) : Bool :=
  !(Ls.any fun C => maskSubset A C && !maskSubset C A)
def tops (p : Input) : List Mask := (lights p).filter (maximal (lights p))
def heavy (Bs : List Mask) (C : Mask) : Bool := !(Bs.any (maskSubset C))
def tollTerm (p : Input) (Bs : List Mask) (i j : ℕ) : ℚ :=
  let C := p.1.2.2.getD j []
  if heavy Bs C && (cutMask p.1.2.1 C).getD i false then p.1.1.2.2.2.getD j 0 else 0
def tariffAt (p : Input) (Bs : List Mask) (i : ℕ) : ℚ :=
  p.1.1.2.2.1.getD i 0 +
    ((List.range p.1.2.2.length).map (tollTerm p Bs i)).sum
def tariff (p : Input) (Bs : List Mask) : List ℚ :=
  (List.range p.1.2.1.2.length).map (tariffAt p Bs)
def compactInput (p : Input) : RuntimeCompactTape.Input :=
  ((p.1.2.1,p.1.1.1),(tops p,(tariff p (tops p),p.2)))
def pick (K : RuntimeJoinInput.KBound) (p : Params) (z : List ℚ) : Mask :=
  let q := compactInput (p,z)
  RuntimeRestore.restorePrune (((p.2.1,p.1.2.1),(q.2.1,RuntimeCompactTape.solveProjected K q)),p.1.1)

theorem light_time : ComputableInPolyTime (fun x : Input × Mask => light x.1 x.2)
    (encProd inputEnc maskEnc) encBool := by
  let x := id' (encIn := encProd inputEnc maskEnc)
  exact rat_le' (cutMass_time.comp ((x.fst'.fst'.snd'.fst'.prod x.snd').prod x.fst'.snd')) (const 2)
theorem lights_time : ComputableInPolyTime lights inputEnc (encList maskEnc) :=
  filterWithInput (test := light) (id' (encIn := inputEnc)).fst'.snd'.snd' light_time
theorem maximal_time : ComputableInPolyTime (fun x : List Mask × Mask => maximal x.1 x.2)
    (encProd (encList maskEnc) maskEnc) encBool := by
  let x := id' (encIn := encProd (encProd (encList maskEnc) maskEnc) maskEnc)
  have f := maskSubset_time.comp (x.fst'.snd'.prod x.snd')
  have k := maskSubset_time.comp (x.snd'.prod x.fst'.snd')
  exact bool_not.comp (anyWithInput (test := fun p C => maskSubset p.2 C && !maskSubset C p.2)
    (fst _ _) (bool_and.comp (f.prod (bool_not.comp k))))
theorem tops_time : ComputableInPolyTime tops inputEnc (encList maskEnc) :=
  filterWithInput (test := fun p A => maximal (lights p) A) lights_time
    (maximal_time.comp ((lights_time.comp (fst _ _)).prod (snd _ _)))
theorem heavy_time : ComputableInPolyTime (fun x : List Mask × Mask => heavy x.1 x.2)
    (encProd (encList maskEnc) maskEnc) encBool := by
  let x := id' (encIn := encProd (encProd (encList maskEnc) maskEnc) maskEnc)
  exact bool_not.comp (anyWithInput (test := fun p A => maskSubset p.2 A)
    (fst _ _) (maskSubset_time.comp (x.fst'.snd'.prod x.snd')))
abbrev tariffInputEnc := encProd inputEnc (encList maskEnc)
abbrev termInputEnc := encProd tariffInputEnc encUnary
theorem tollTerm_time : ComputableInPolyTime
    (fun x : ((Input × List Mask) × ℕ) × ℕ => tollTerm x.1.1.1 x.1.1.2 x.1.2 x.2)
    (encProd termInputEnc encUnary) encRat := by
  let x := id' (encIn := encProd termInputEnc encUnary)
  let p := x.fst'.fst'.fst'
  have C := listGetDWithInput p.fst'.snd'.snd' x.snd' ([] : Mask)
  have h := heavy_time.comp (x.fst'.fst'.snd'.prod C)
  have cut := cutMask_time.comp (p.fst'.snd'.fst'.prod C)
  have c := listGetDWithInput cut x.fst'.snd' false
  exact (bool_and.comp (h.prod c)).ite
    (listGetDWithInput p.fst'.fst'.snd'.snd'.snd' x.snd' (0:ℚ)) (const 0)
theorem tariffAt_time : ComputableInPolyTime
    (fun x : (Input × List Mask) × ℕ => tariffAt x.1.1 x.1.2 x.2)
    termInputEnc encRat := by
  let x := id' (encIn := termInputEnc)
  let p := x.fst'.fst'
  have n := (length_list maskEnc).comp p.fst'.snd'.snd'
  exact rat_add' (listGetDWithInput p.fst'.fst'.snd'.snd'.fst' x.snd' (0:ℚ))
    (rat_sum.comp (listTabulate n tollTerm_time))
theorem tariff_time : ComputableInPolyTime (fun x : Input × List Mask => tariff x.1 x.2)
    tariffInputEnc ratListEnc := by
  let x := id' (encIn := tariffInputEnc)
  exact listTabulate ((length_list edgeEnc).comp x.fst'.fst'.snd'.fst'.snd') tariffAt_time
theorem compactInput_time : ComputableInPolyTime compactInput inputEnc RuntimeCompactTape.inputEnc := by
  let x := id' (encIn := inputEnc)
  exact (x.fst'.snd'.fst'.prod x.fst'.fst'.fst').prod
    (tops_time.prod ((tariff_time.comp (x.prod tops_time)).prod x.snd'))
theorem pick_time (K : RuntimeJoinInput.KBound) : ComputableInPolyTime
    (fun x : Input => pick K x.1 x.2) inputEnc maskEnc := by
  let x := id' (encIn := inputEnc)
  let q := compactInput_time
  let h := (RuntimeCompactTape.solveProjected_time K).comp q
  exact RuntimeRestore.restorePrune_time.comp
    (((x.fst'.snd'.fst'.prod x.fst'.fst'.snd'.fst').prod (q.snd'.fst'.prod h)).prod x.fst'.fst'.fst')

#print axioms pick_time
end PCTSP.RuntimeDirection
