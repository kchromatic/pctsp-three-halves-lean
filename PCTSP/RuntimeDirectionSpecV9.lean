module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeDirectionV9
public import PCTSP.RuntimeCompactTapeCorrectV9

@[expose] public section

namespace PCTSP.RuntimeDirection
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open Contraction (FreeInterior Blocks)
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)

def pack : Params :=
  ((mask v T,(mask k D,(values k l,regions.map w))),(netPack g v k,regions.map (mask v)))

variable (z : E → ℚ)
local notation "p" => (pack g v k T D regions l w,values k z)
local notation "U" => regions.toFinset
local notation "L" => Interpolation.low g U z
local notation "B" => TwinStep.tops L
local notation "H" => DiscountedV6.canonicalHeavy g U z
local notation "b" => Interpolation.tariff g l H w

theorem light_mask (C : Finset V) :
    light p (mask v C) = decide (mass z (g.cut C) ≤ 2) := by
  unfold light pack
  dsimp only
  rw [cutMass_mask]

theorem filter_pack_eq {A X : Type} (f : A → Bool) (q : X → Bool) (h : A → X)
    (he : ∀ a, q (h a) = f a) (xs : List A) : (xs.map h).filter q = (xs.filter f).map h := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.filter_cons,he,ih]
    split <;> simp

theorem lights_mask :
    lights p = (regions.filter (fun C => decide (mass z (g.cut C) ≤ 2))).map (mask v) := by
  change (regions.map (mask v)).filter (light p) = _
  exact filter_pack_eq _ _ _ (light_mask g v k T D regions l w z) regions

theorem light_list_set :
    (regions.filter (fun C => decide (mass z (g.cut C) ≤ 2))).toFinset = L := by
  ext C
  simp [Interpolation.low]

theorem maximal_mask (Ls : List (Finset V)) (A : Finset V) :
    maximal (Ls.map (mask v)) (mask v A) =
      decide (∀ C ∈ Ls.toFinset, A ⊆ C → C = A) := by
  apply Bool.eq_iff_iff.mpr
  simp only [maximal,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true]
  simp only [List.mem_map,exists_exists_and_eq_and,maskSubset_mask, Bool.and_eq_true,
    decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,List.mem_toFinset]
  constructor
  · intro hn C hC hAC
    exact Subset.antisymm (not_not.mp (fun h => hn ⟨C,hC,hAC,h⟩)) hAC
  · intro h ⟨C,hC,hAC,hCA⟩
    exact hCA (h C hC hAC ▸ Subset.refl _)

theorem tops_mask :
    tops p = (regions.filter (· ∈ B)).map (mask v) := by
  unfold tops
  rw [lights_mask]
  rw [filter_pack_eq (fun A => decide (∀ C ∈ L, A ⊆ C → C = A)) _ _
    (fun A => by rw [maximal_mask,light_list_set])]
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro A hA
  simp [TwinStep.tops,Interpolation.low,List.mem_toFinset,hA,Bool.and_comm]

theorem blocks_toFinset : (regions.filter (· ∈ B)).toFinset = B := by
  have hBL : B ⊆ L := filter_subset _ _
  have hLU : L ⊆ U := filter_subset _ _
  ext C
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (hLU (hBL h)),h⟩⟩

theorem heavy_mask (C : Finset V) (hC : C ∈ regions) :
    heavy (tops p) (mask v C) = decide (C ∈ H) := by
  rw [tops_mask]
  apply Bool.eq_iff_iff.mpr
  simp only [heavy,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true]
  simp only [List.mem_map,exists_exists_and_eq_and,maskSubset_mask,decide_eq_true_eq]
  simp only [DiscountedV6.canonicalHeavy,mem_filter,List.mem_toFinset,hC,true_and]
  apply not_congr
  constructor
  · rintro ⟨A,hA,hCA⟩
    exact ⟨A,of_decide_eq_true (List.mem_filter.mp hA).2,hCA⟩
  · rintro ⟨A,hA,hCA⟩
    exact ⟨A,List.mem_toFinset.mp (by rw [blocks_toFinset]; exact hA),hCA⟩

theorem tollTerm_get (e : E) (j : ℕ) (hj : j < regions.length) :
    tollTerm p (tops p) (k e).val j =
      (if regions[j] ∈ H ∧ e ∈ g.cut regions[j] then w regions[j] else 0) := by
  unfold tollTerm pack
  dsimp only
  have hlen : j < (regions.map (mask v)).length := by simpa using hj
  have hlen' : j < (regions.map w).length := by simpa using hj
  rw [List.getD_eq_getElem _ _ hlen,List.getElem_map]
  change (if heavy (tops p) (mask v regions[j]) && (cutMask (netPack g v k) (mask v regions[j])).getD (k e).val false then
    (regions.map w).getD j 0 else 0) = _
  rw [heavy_mask g v k T D regions l w z _ (List.getElem_mem hj),cutMask_mask,mask_get]
  rw [List.getD_eq_getElem _ _ hlen',List.getElem_map]
  simp

theorem sum_regions (f : Finset V → ℚ) (hn : regions.Nodup) :
    (regions.map f).sum = ∑ C ∈ U, f C := by
  induction regions with
  | nil => simp
  | cons C tail ih =>
    obtain ⟨hC,hL⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons]
    rw [sum_insert (by simpa using hC),ih hL]

theorem tariffAt_value (hn : regions.Nodup) (e : E) :
    tariffAt p (tops p) (k e).val = b e := by
  unfold tariffAt
  change (values k l).getD (k e).val 0 +
    ((List.range (regions.map (mask v)).length).map (tollTerm p (tops p) (k e).val)).sum = _
  rw [values_get,List.length_map]
  have hlist : (List.range regions.length).map (tollTerm p (tops p) (k e).val) =
      regions.map (fun C => if C ∈ H ∧ e ∈ g.cut C then w C else 0) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.length_map,List.length_range] at hi
      simp only [List.getElem_map,List.getElem_range]
      exact tollTerm_get g v k T D regions l w z e i hi
  rw [hlist,sum_regions _ _ hn]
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
    tariff p (tops p) = values k b := by
  unfold tariff
  change (List.range (netPack g v k).2.length).map (tariffAt p (tops p)) = _
  rw [netPack_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  rw [k.symm_apply_apply]
  exact tariffAt_value g v k T D regions l w z hn e

theorem compactInput_pack (hn : regions.Nodup) :
    compactInput p = RuntimeCompactTape.pack g T v k (regions.filter (· ∈ B)) b z := by
  unfold compactInput
  rw [tariff_values g v k T D regions l w z hn,tops_mask]
  rfl

/-- Actual native direction on the current interpolation point. The region
list enumerates exactly U; the history supplies structural hypotheses only. -/
theorem pick_spec {R : Finset V} (f : Growth.Forest g R)
    (htEven : Even T.card)
    (hfam : U ⊆ f.fam) (hq : ∀ C ∈ U, Disjoint C R)
    (ht : ∀ C ∈ U, Disjoint T C)
    (hl0 : ∀ e ∈ f.D, l e = 0)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (hreg : regions.Nodup) (hz : Interpolation.admissible g T z)
    (K : RuntimeJoinInput.KBound) :
    ∃ J, pick K (pack g v k T f.D regions l w) (values k z) = mask k J ∧
      Interpolation.direction g T l U H w z J ∧ Minimal g T J := by
  have lu : L ⊆ U := filter_subset _ _
  have bl : B ⊆ L := filter_subset _ _
  have bu := bl.trans lu
  have hu : H ⊆ U := filter_subset _ _
  have lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C :=
    fun A hA C hC => f.laminar A (hfam hA) C (hfam hC)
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
  have cap : ∀ A ∈ B, mass z (g.cut A) ≤ 2 := fun A ha =>
    (mem_filter.mp (bl ha)).2
  let Bs := regions.filter (· ∈ B)
  have hBs : Bs.toFinset = B := blocks_toFinset g regions z
  obtain ⟨Q,hQmask,hQ,hcost,hdeg⟩ := RuntimeCompactTape.solveProjected_capped g T v k Bs b z
    (hreg.filter _) (by rwa [hBs]) (by rwa [hBs]) hz' (by rwa [hBs]) hb K
  rw [hBs] at hQ hdeg
  have lam' : ∀ A ∈ U \ H, ∀ C ∈ U \ H, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C :=
    fun A hA C hC => lam A (mem_sdiff.mp hA).1 C (mem_sdiff.mp hC).1
  have hfree : FreeInterior g (U \ H) (ExecutableRestoreV8.indicator f.D) :=
    f.free (sdiff_subset.trans hfam) (fun C hC => hq C (mem_sdiff.mp hC).1)
      (fun e he => if_pos he)
  have hbzero : ∀ C ∈ B, ∀ e ∈ f.D, g.a e ∈ C → g.b e ∈ C → b e = 0 := by
    intro C hC e he h1 h2
    change Interpolation.tariff g l H w e = 0
    rw [Interpolation.tariff,hl0 e he,zero_add]
    apply sum_eq_zero
    intro F hF
    apply if_neg
    intro hcross
    rcases (lam F (hu hF) C (bu hC)).resolve_left (hh F hF C hC) with h|h
    · exact (Contraction.mem_cut.mp hcross).elim (fun k => k.2 (h h2)) (fun k => k.2 (h h1))
    · exact (Contraction.mem_cut.mp hcross).elim (fun k => disjoint_left.mp h k.1 h1)
        (fun k => disjoint_left.mp h k.1 h2)
  obtain ⟨hG,hG',hinside⟩ := ExecutableRestoreV8.restore_spec (ExecutableRestoreV8.history_acyclic f) vs es hv he regions hreg
    (fun C hC => List.mem_toFinset.mp (bu hC)) hB bu' (fun A ha => ht A (mem_sdiff.mp ha).1)
    hb lam' hfree hbzero hQ hdeg
  obtain ⟨J,hsub,hjmask,hj,hm⟩ := RuntimeRestore.restorePrune_spec g T htEven v k vs es hv he f.D Q Bs hG
  refine ⟨J,?_,⟨hj,hu,?_,?_,?_⟩,hm⟩
  · unfold pick
    rw [compactInput_pack g v k T f.D regions l w z hreg]
    change RuntimeRestore.restorePrune (((netPack g v k,mask k f.D),(Bs.map (mask v),
      RuntimeCompactTape.solveProjected K (RuntimeCompactTape.pack g T v k Bs b z))),mask v T) = _
    rw [hQmask]
    exact hjmask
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

#print axioms pick_spec
end PCTSP.RuntimeDirection
