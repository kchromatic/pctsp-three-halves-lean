module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeQuotaLoopV11
public import PCTSP.RuntimeQuotaRestoreV11
public import PCTSP.RuntimeDirectionSpecV9

@[expose] public section

/-! Native quota-aware direction construction. The contract of the capped
subroutine is separated out from the actual light blocks and restoration. -/
namespace PCTSP.RuntimeQuotaDirection
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

abbrev Params := RuntimeQuotaLoop.Params RuntimeDirection.Aux
abbrev Input := RuntimeQuotaLoop.Input RuntimeDirection.Aux
abbrev inputEnc := RuntimeQuotaLoop.inputEnc RuntimeDirection.auxEnc
abbrev CapInput := RuntimeCompactTape.Input × List ℚ
abbrev capInputEnc := encProd RuntimeCompactTape.inputEnc ratListEnc
abbrev capItemEnc := encProd maskEnc encRat

def base (p : Input) : RuntimeDirection.Input := ((p.1.1.1,p.1.2),p.2)
def light (p : Input) (C : Mask × ℚ) : Bool := decide (cutMass p.1.2.1 C.1 p.2 ≤ C.2)
def lights (p : Input) : List (Mask × ℚ) := (p.1.2.2.zip p.1.1.2).filter (light p)
def maximalPairs (L : List (Mask × ℚ)) : List (Mask × ℚ) :=
  L.filter (fun C => RuntimeDirection.maximal (L.map Prod.fst) C.1)
def topPairs (p : Input) : List (Mask × ℚ) := maximalPairs (lights p)
def tops (p : Input) : List Mask := (topPairs p).map Prod.fst
def topCaps (p : Input) : List ℚ := (topPairs p).map Prod.snd
def priced (p : Input) : Mask := p.1.2.2.map (RuntimeDirection.heavy (tops p))
def compactInput (p : Input) : CapInput :=
  (((p.1.2.1,p.1.1.1.1),(tops p,(RuntimeDirection.tariff (base p) (tops p),p.2))),topCaps p)
def pick (capSolve : CapInput → Mask) (p : Params) (z : List ℚ) : Mask × Mask :=
  let q := compactInput (p,z)
  (RuntimeRestore.restorePrune (((p.2.1,p.1.1.2.1),(q.1.2.1,capSolve q)),p.1.1.1),priced (p,z))

theorem base_time : ComputableInPolyTime base inputEnc RuntimeDirection.inputEnc := by
  let p := id' (encIn := inputEnc)
  exact (p.fst'.fst'.fst'.prod p.fst'.snd').prod p.snd'

theorem light_time : ComputableInPolyTime (fun x : Input × (Mask × ℚ) => light x.1 x.2)
    (encProd inputEnc capItemEnc) encBool := by
  let p := fst inputEnc capItemEnc
  let C := snd inputEnc capItemEnc
  exact rat_le' (cutMass_time.comp ((p.fst'.snd'.fst'.prod C.fst').prod p.snd')) C.snd'

theorem lights_time : ComputableInPolyTime lights inputEnc (encList capItemEnc) := by
  let p := id' (encIn := inputEnc)
  exact filterWithInput (test := light)
    ((zip maskEnc encRat).comp (p.fst'.snd'.snd'.prod p.fst'.fst'.snd')) light_time

theorem maximalPairs_time : ComputableInPolyTime maximalPairs (encList capItemEnc) (encList capItemEnc) := by
  unfold maximalPairs
  exact filterWithInput (test := fun L C => RuntimeDirection.maximal (L.map Prod.fst) C.1) id'
    (RuntimeDirection.maximal_time.comp (((map (fst maskEnc encRat)).comp (fst _ _)).prod (snd _ _).fst'))

theorem topPairs_time : ComputableInPolyTime topPairs inputEnc (encList capItemEnc) :=
  maximalPairs_time.comp lights_time

theorem tops_time : ComputableInPolyTime tops inputEnc (encList maskEnc) :=
  (map (fst maskEnc encRat)).comp topPairs_time

theorem topCaps_time : ComputableInPolyTime topCaps inputEnc ratListEnc :=
  (map (snd maskEnc encRat)).comp topPairs_time

theorem priced_time : ComputableInPolyTime priced inputEnc maskEnc :=
  mapWithInput (id' (encIn := inputEnc)).fst'.snd'.snd'
    (RuntimeDirection.heavy_time.comp ((tops_time.comp (fst _ _)).prod (snd _ _)))

theorem compactInput_time : ComputableInPolyTime compactInput inputEnc capInputEnc := by
  let p := id' (encIn := inputEnc)
  exact ((p.fst'.snd'.fst'.prod p.fst'.fst'.fst'.fst').prod
    (tops_time.prod ((RuntimeDirection.tariff_time.comp (base_time.prod tops_time)).prod p.snd'))).prod topCaps_time

theorem pick_time {capSolve : CapInput → Mask} (h : ComputableInPolyTime capSolve capInputEnc maskEnc) :
    ComputableInPolyTime (fun p : Input => pick capSolve p.1 p.2) inputEnc RuntimeQuotaLoop.pickEnc := by
  let p := id' (encIn := inputEnc)
  let q := compactInput_time
  exact (RuntimeRestore.restorePrune_time.comp
    (((p.fst'.snd'.fst'.prod p.fst'.fst'.fst'.snd'.fst').prod (q.fst'.snd'.fst'.prod (h.comp q))).prod
      p.fst'.fst'.fst'.fst')).prod priced_time

def roundState (capSolve : CapInput → Mask) (p : Input) := RuntimeQuotaLoop.solve (pick capSolve) p

theorem roundState_time {capSolve : CapInput → Mask} (h : ComputableInPolyTime capSolve capInputEnc maskEnc) :
    ComputableInPolyTime (roundState capSolve) inputEnc RuntimeInterpolation.stateEnc :=
  RuntimeQuotaLoop.solve_time RuntimeDirection.auxEnc (pick_time h)

#print axioms roundState_time
end PCTSP.RuntimeQuotaDirection


namespace PCTSP.RuntimeQuotaDirection
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open Contraction (FreeInterior Blocks)
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
variable (q : Finset V → ℕ) (z : E → ℚ)
local notation "cap" => (fun C => (q C : ℚ))
def pack : Params :=
  (((RuntimeDirection.pack g v k T D regions l w).1,regions.map cap),
    (RuntimeDirection.pack g v k T D regions l w).2)
local notation "p" => (pack g v k T D regions l w q,values k z)
local notation "p0" => (RuntimeDirection.pack g v k T D regions l w,values k z)
local notation "U" => regions.toFinset
local notation "L" => Quota.low g U cap z
local notation "B" => TwinStep.tops L
def canonicalHeavy (u bs : Finset (Finset V)) := u.filter (fun C => ¬ ∃ A ∈ bs, C ⊆ A)
local notation "H" => (canonicalHeavy U B)
local notation "b" => Interpolation.tariff g l H w

theorem base_pack : base p = p0 := rfl
theorem light_mask (C : Finset V) :
    light p (mask v C,cap C) = decide (mass z (g.cut C) ≤ cap C) := by
  unfold light pack RuntimeDirection.pack
  dsimp only
  rw [cutMass_mask]

private theorem zip_map_map {X Y Z : Type} (f : X → Y) (h : X → Z) (xs : List X) :
    (xs.map f).zip (xs.map h) = xs.map (fun x => (f x,h x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem lights_mask :
    lights p = (regions.filter (fun C => decide (mass z (g.cut C) ≤ cap C))).map (fun C => (mask v C,cap C)) := by
  change ((regions.map (mask v)).zip (regions.map cap)).filter (light p) = _
  rw [zip_map_map]
  exact RuntimeDirection.filter_pack_eq _ _ _ (light_mask g v k T D regions l w q z) regions

theorem light_list_set :
    (regions.filter (fun C => decide (mass z (g.cut C) ≤ cap C))).toFinset = L := by
  ext C
  simp [Quota.low]

theorem topPairs_mask :
    topPairs p = (regions.filter (· ∈ B)).map (fun C => (mask v C,cap C)) := by
  unfold topPairs maximalPairs
  rw [lights_mask]
  simp only [List.map_map,Function.comp_def]
  rw [RuntimeDirection.filter_pack_eq (fun A => decide (∀ C ∈ L, A ⊆ C → C = A)) _ _
    (fun A => by rw [RuntimeDirection.maximal_mask,light_list_set])]
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro A hA
  simp [TwinStep.tops,Quota.low,List.mem_toFinset,hA,Bool.and_comm]

theorem tops_mask :
    tops p = (regions.filter (· ∈ B)).map (mask v) := by simp [tops,topPairs_mask,List.map_map,Function.comp_def]

theorem topCaps_values :
    topCaps p = (regions.filter (· ∈ B)).map cap := by simp [topCaps,topPairs_mask,List.map_map,Function.comp_def]
theorem blocks_toFinset : (regions.filter (· ∈ B)).toFinset = B := by
  have hBL : B ⊆ L := filter_subset _ _
  have hLU : L ⊆ U := filter_subset _ _
  ext C
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (hLU (hBL h)),h⟩⟩

theorem heavy_mask (C : Finset V) (hC : C ∈ regions) :
    RuntimeDirection.heavy (tops p) (mask v C) = decide (C ∈ H) := by
  rw [tops_mask]
  apply Bool.eq_iff_iff.mpr
  simp only [RuntimeDirection.heavy,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true]
  simp only [List.mem_map,exists_exists_and_eq_and,maskSubset_mask,decide_eq_true_eq]
  simp only [canonicalHeavy,mem_filter,List.mem_toFinset,hC,true_and]
  apply not_congr
  constructor
  · rintro ⟨A,hA,hCA⟩
    exact ⟨A,of_decide_eq_true (List.mem_filter.mp hA).2,hCA⟩
  · rintro ⟨A,hA,hCA⟩
    exact ⟨A,List.mem_toFinset.mp (by rw [blocks_toFinset]; exact hA),hCA⟩

theorem tollTerm_get (e : E) (j : ℕ) (hj : j < regions.length) :
    RuntimeDirection.tollTerm p0 (tops p) (k e).val j =
      (if regions[j] ∈ H ∧ e ∈ g.cut regions[j] then w regions[j] else 0) := by
  unfold RuntimeDirection.tollTerm RuntimeDirection.pack
  dsimp only
  have hlen : j < (regions.map (mask v)).length := by simpa using hj
  have hlen' : j < (regions.map w).length := by simpa using hj
  rw [List.getD_eq_getElem _ _ hlen,List.getElem_map]
  change (if RuntimeDirection.heavy (tops p) (mask v regions[j]) && (cutMask (netPack g v k) (mask v regions[j])).getD (k e).val false then
    (regions.map w).getD j 0 else 0) = _
  rw [heavy_mask g v k T D regions l w q z _ (List.getElem_mem hj),cutMask_mask,mask_get]
  rw [List.getD_eq_getElem _ _ hlen',List.getElem_map]
  simp

theorem tariffAt_value (hn : regions.Nodup) (e : E) :
    RuntimeDirection.tariffAt p0 (tops p) (k e).val = b e := by
  unfold RuntimeDirection.tariffAt
  change (values k l).getD (k e).val 0 +
    ((List.range (regions.map (mask v)).length).map (RuntimeDirection.tollTerm p0 (tops p) (k e).val)).sum = _
  rw [values_get,List.length_map]
  have hlist : (List.range regions.length).map (RuntimeDirection.tollTerm p0 (tops p) (k e).val) =
      regions.map (fun C => if C ∈ H ∧ e ∈ g.cut C then w C else 0) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.length_map,List.length_range] at hi
      simp only [List.getElem_map,List.getElem_range]
      exact tollTerm_get g v k T D regions l w q z e i hi
  rw [hlist,RuntimeDirection.sum_regions _ _ hn]
  unfold Interpolation.tariff Second.load
  congr 1
  have hH : H ⊆ U := filter_subset _ _
  calc
    _ = ∑ C ∈ U, if C ∈ H then (if e ∈ g.cut C then w C else 0) else 0 := by
      apply sum_congr rfl
      intro C _
      by_cases h : C ∈ H <;> simp [h]
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext C
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨hH h,h⟩⟩

theorem tariff_values (hn : regions.Nodup) :
    RuntimeDirection.tariff p0 (tops p) = values k b := by
  unfold RuntimeDirection.tariff
  change (List.range (netPack g v k).2.length).map (RuntimeDirection.tariffAt p0 (tops p)) = _
  rw [netPack_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  rw [k.symm_apply_apply]
  exact tariffAt_value g v k T D regions l w q z hn e

theorem compactInput_pack (hn : regions.Nodup) :
    compactInput p = (RuntimeCompactTape.pack g T v k (regions.filter (· ∈ B)) b z, (regions.filter (· ∈ B)).map cap) := by
  unfold compactInput
  rw [base_pack,topCaps_values,tariff_values g v k T D regions l w q z hn,tops_mask]
  rfl


theorem priced_pack : priced p = regions.map (fun C => decide (C ∈ H)) := by
  unfold priced
  change ((regions.map (mask v)).map (RuntimeDirection.heavy (tops p))) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro C hC
  exact heavy_mask g v k T D regions l w q z C hC

/-- An isolated contract for the not-yet-refined capped join primitive:
the actual native return is a contracted join satisfying arbitrary positional
caps, not merely an existentially chosen edge set. -/
def CapCorrect (capSolve : CapInput → Mask) : Prop :=
  ∀ (T : Finset V) (Bs : List (Finset V)) (c z : E → ℚ) (q : Finset V → ℕ),
    Bs.Nodup → Blocks Bs.toFinset →
    (∀ C ∈ Bs.toFinset, Disjoint T C) → Interpolation.admissible g T z →
    (∀ C ∈ Bs.toFinset, mass z (g.cut C) ≤ q C) →
    (∀ C ∈ Bs.toFinset, 0 < q C) →
    (∀ C ∈ Bs.toFinset, Even (q C)) →
    (∀ e, 0 ≤ c e) →
    ∃ Q, capSolve (RuntimeCompactTape.pack g T v k Bs c z,Bs.map (fun C => (q C : ℚ))) = mask k Q ∧
      Join (TwinStep.contract g Bs.toFinset) (TwinStep.tags T) Q ∧
      cost c (ind Q) ≤ cost c z ∧ ∀ C ∈ Bs.toFinset,
      (Q ∩ (TwinStep.contract g Bs.toFinset).cut {C}).card ≤ q C

theorem pick_general_spec
    (htEven : Even T.card)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hacyc : ExecutableRestoreV8.Acyclic g D)
    (hfreeAll : Contraction.FreeInterior g U (ExecutableRestoreV8.indicator D))
    (ht : ∀ C ∈ U, Disjoint T C)
    (hl0 : ∀ e ∈ D, l e = 0)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (hreg : regions.Nodup) (hz : Interpolation.admissible g T z)
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → q A ≤ q C)
    (hp : ∀ C ∈ U, 0 < q C) (hev : ∀ C ∈ U, Even (q C))
    (capSolve : CapInput → Mask) (hsolver : CapCorrect g v k capSolve) :
    ∃ J, pick capSolve (pack g v k T D regions l w q) (values k z) = (mask k J,regions.map (fun C => decide (C ∈ H))) ∧
      Quota.direction g T l U H w cap z J ∧ Minimal g T J := by
  have lu : L ⊆ U := filter_subset _ _
  have bl : B ⊆ L := filter_subset _ _
  have bu := bl.trans lu
  have hu : H ⊆ U := filter_subset _ _
  have hh : ∀ F ∈ H, ∀ A ∈ B, ¬ F ⊆ A :=
    fun F hF A hA h => (mem_filter.mp hF).2 ⟨A,hA,h⟩
  have cover : ∀ C ∈ U \ H, ∃ A ∈ B, C ⊆ A := by
    intro C hc
    obtain ⟨a,n⟩ := mem_sdiff.mp hc
    by_contra hn
    exact n (mem_filter.mpr ⟨a,hn⟩)
  have bu' : B ⊆ U \ H := fun A ha =>
    mem_sdiff.mpr ⟨bu ha,fun h => hh A h A ha (Subset.refl _)⟩
  have hB : Blocks B := TwinStep.tops_disjoint (fun A hA C hC => lam A (lu hA) C (lu hC))
  have bt : ∀ A ∈ B, Disjoint T A := fun A h => ht _ (bu h)
  have hb : ∀ e, 0 ≤ b e := TwinStep.tariff_nonneg hu hl hw
  have hz' : EJ.Feas g T z := ⟨fun e => (hz.1 e).1,hz.2⟩
  have hcap : ∀ A ∈ B, mass z (g.cut A) ≤ q A := fun A ha =>
    (mem_filter.mp (bl ha)).2
  let Bs := regions.filter (· ∈ B)
  have hBs : Bs.toFinset = B := blocks_toFinset g regions q z
  obtain ⟨Q,hQmask,hQ,hcost,hdeg⟩ := hsolver T Bs b z q
    (hreg.filter _) (by rwa [hBs]) (by rwa [hBs]) hz (by rwa [hBs])
    (fun C hC => hp C (bu (hBs ▸ hC))) (fun C hC => hev C (bu (hBs ▸ hC))) hb
  rw [hBs] at hQ hdeg
  have lam' : ∀ A ∈ U \ H, ∀ C ∈ U \ H, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C :=
    fun A hA C hC => lam A (mem_sdiff.mp hA).1 C (mem_sdiff.mp hC).1
  have hfree : FreeInterior g (U \ H) (ExecutableRestoreV8.indicator D) :=
    fun C hC S hs hn => hfreeAll C (mem_sdiff.mp hC).1 S hs hn
  have hbzero : ∀ C ∈ B, ∀ e ∈ D, g.a e ∈ C → g.b e ∈ C → b e = 0 := by
    intro C hC e he h1 h2
    rw [Interpolation.tariff,hl0 e he,zero_add]
    apply sum_eq_zero
    intro F hF
    apply ite_eq_right
    intro hcross
    rcases (lam F (hu hF) C (bu hC)).resolve_left (hh F hF C hC) with h|h
    · exact (Contraction.mem_cut.mp hcross).elim (fun k => k.2 (h h2)) (fun k => k.2 (h h1))
    · exact (Contraction.mem_cut.mp hcross).elim (fun k => disjoint_left.mp h k.1 h1)
        (fun k => disjoint_left.mp h k.1 h2)
  obtain ⟨hG,hG',hinside⟩ := RuntimeQuotaRestore.restore_general_spec hacyc vs es hv he regions hreg
    (fun C hC => List.mem_toFinset.mp (bu hC)) hB bu' (fun A ha => ht A (mem_sdiff.mp ha).1)
    hb lam' hfree hbzero hQ q hdeg (fun A hA C hC hCA => mono A (bu hA) C (mem_sdiff.mp hC).1 hCA)
  obtain ⟨J,hsub,hjmask,hj,hm⟩ := RuntimeRestore.restorePrune_spec g T htEven v k vs es hv he D Q Bs hG
  refine ⟨J,?_,⟨hj,hu,?_,?_,?_⟩,hm⟩
  · unfold pick
    rw [compactInput_pack g v k T D regions l w q z hreg,priced_pack g v k T D regions l w q z]
    change (RuntimeRestore.restorePrune (((netPack g v k,mask k D),(Bs.map (mask v),
      capSolve (RuntimeCompactTape.pack g T v k Bs b z,Bs.map cap))),mask v T),_) = _
    rw [hQmask,hjmask]
  · intro C hc
    exact lt_of_not_ge fun h => (mem_filter.mp hc).2 (TwinStep.covered
      (mem_filter.mpr ⟨hu hc,h⟩))
  · intro C hc hn
    have hu' := mem_sdiff.mpr ⟨hc,hn⟩
    obtain ⟨A,hA,hCA⟩ := cover C hu'
    apply le_trans _ (hinside A hA C hu' hCA)
    rw [mass_ind,mass_ind]
    exact_mod_cast card_le_card (inter_subset_inter hsub (Subset.refl (g.cut C)))
  · apply le_trans _ (hG'.trans hcost)
    rw [cost_ind,cost_ind]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hb e)



theorem roundState_spec
    (htEven : Even T.card)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hacyc : ExecutableRestoreV8.Acyclic g D)
    (hfree : FreeInterior g U (ExecutableRestoreV8.indicator D))
    (ht : ∀ C ∈ U, Disjoint T C)
    (hl0 : ∀ e ∈ D, l e = 0)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (hreg : regions.Nodup) (hz : EJ.Feas g T z)
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → q A ≤ q C)
    (hp : ∀ C ∈ U, 0 < q C) (hev : ∀ C ∈ U, Even (q C))
    (capSolve : CapInput → Mask) (hsolver : CapCorrect g v k capSolve) :
    ∃ steps J, roundState capSolve p = ([],(true,mask k J)) ∧
      Quota.Execution g T l U w cap (TwinStep.clip z) steps J ∧
      Join g T J ∧ Minimal g T J ∧
      Quota.energy g l U w cap (ind J) ≤ Quota.energy g l U w cap z ∧
      steps ≤ regions.length+1 := by
  have hpick : RuntimeQuotaLoop.PickCorrect g v k (Prod.fst (RuntimeDirection.pack g v k T D regions l w)) regions T l w q (pick capSolve) := by
    intro zz hzz
    obtain ⟨J,hj,hdir,hm⟩ := pick_general_spec g v k T D regions l w q zz htEven lam hacyc hfree ht hl0 hl hw vs es hv he hreg hzz mono hp hev capSolve hsolver
    exact ⟨_,J,hj,hdir,hm⟩
  exact RuntimeQuotaLoop.solve_spec g v k (Prod.fst (RuntimeDirection.pack g v k T D regions l w)) regions T l w q (pick capSolve) hpick hw hl z hz

#print axioms pick_general_spec
#print axioms roundState_spec
end PCTSP.RuntimeQuotaDirection
