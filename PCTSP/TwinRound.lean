module

public import PCTSP.Twins
public import PCTSP.TwinStep

@[expose] public section

namespace PCTSP.TwinStep
open Finset Model Interpolation
open Contraction (FreeInterior Blocks)
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {T : Finset V} {U : Finset (Finset V)} {J : Finset E}
    {g : Graph V E} {l z : E → ℚ} {w : Finset V → ℚ}

variable (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)

include lam ht hf hl hw in
theorem direction_exists (hz : admissible g T z) :
    ∃ H J, direction g T l U H w z J := by
  let L := low g U z
  let B := tops L
  let H := U.filter fun C => ¬ ∃ A ∈ B, C ⊆ A
  let b := tariff g l H w
  have lu : L ⊆ U := filter_subset _ _
  have bl : B ⊆ L := filter_subset _ _
  have bu := bl.trans lu
  have hu : H ⊆ U := filter_subset _ _
  have hh : ∀ D ∈ H, ∀ A ∈ B, ¬ D ⊆ A :=
    fun D hD A hA h => (mem_filter.mp hD).2 ⟨A,hA,h⟩
  have cover : ∀ C ∈ U \ H, ∃ A ∈ B, C ⊆ A := by
    intro C hc
    obtain ⟨a,n⟩ := mem_sdiff.mp hc
    by_contra hn
    exact n (mem_filter.mpr ⟨a,hn⟩)
  have bu' : B ⊆ U \ H := fun A ha =>
    mem_sdiff.mpr ⟨bu ha,fun h => hh A h A ha (Subset.refl _)⟩
  have hB : Blocks B := tops_disjoint (fun A hA C hC => lam A (lu hA) C (lu hC))
  have bt : ∀ A ∈ B, Disjoint T A := fun A h => ht _ (bu h)
  have hb : ∀ e, 0 ≤ b e := tariff_nonneg hu hl hw
  have hz' : EJ.Feas g T z := ⟨fun e => (hz.1 e).1,hz.2⟩
  have cap : ∀ A ∈ B, mass z ((contract g B).cut {A}) ≤ 2 := by
    intro A ha
    rw [pull_cut,pull_block hB ha]
    exact (mem_filter.mp (bl ha)).2
  obtain ⟨Q,hQ,hcost,hdeg⟩ := Twins.capped B (pull_feas bt hz') cap (tags_disjoint bt) hb
  have free : FreeInterior g (U \ H) b := tariff_free lam hf bu hu hh cover
  have lift := Contraction.lift_of_free
    (fun A hA C hC => lam A (mem_sdiff.mp hA).1 C (mem_sdiff.mp hC).1) free
  obtain ⟨G,hG,hG',hinside⟩ := restore hB bu'
    (fun A ha => ht A (mem_sdiff.mp ha).1) hb lift hQ hdeg
  refine ⟨H,G,hG,hu,?_,?_,hG'.trans hcost⟩
  · intro C hc
    exact lt_of_not_ge fun h => (mem_filter.mp hc).2 (covered (U := L)
      (mem_filter.mpr ⟨hu hc,h⟩))
  · intro C hc hn
    have hu' := mem_sdiff.mpr ⟨hc,hn⟩
    obtain ⟨A,hA,hCA⟩ := cover C hu'
    exact hinside A hA C hu' hCA

def clip (z : E → ℚ) (e : E) := min (z e) 1

omit [DecidableEq E] [Fintype V] in
lemma clip_admissible (hz : EJ.Feas g T z) : admissible g T (clip z) := by
  have hn : ∀ e, 0 ≤ clip z e := fun e => le_min (hz.1 e) zero_le_one
  refine ⟨fun e => ⟨hn e,min_le_right _ _⟩,?_⟩
  intro S hs
  by_cases h : ∀ e ∈ g.cut S, z e ≤ 1
  · have hh : mass (clip z) (g.cut S) = mass z (g.cut S) :=
      sum_congr rfl fun e he => min_eq_left (h e he)
    rw [hh]
    exact hz.2 S hs
  · push_neg at h
    obtain ⟨e,he,h'⟩ := h
    exact (le_min h'.le le_rfl).trans (single_le_sum (f := clip z) (fun i _ => hn i) he)

omit [DecidableEq E] [Fintype V] in
lemma clip_energy (g : Graph V E) (z : E → ℚ) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) :
    energy g l U w (clip z) ≤ energy g l U w z := by
  apply add_le_add
  · exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hl e)
  · apply sum_le_sum
    intro C hc
    apply mul_le_mul_of_nonneg_left _ (hw C hc)
    exact max_le_max (sub_le_sub (sum_le_sum (fun _ _ => min_le_left _ _)) le_rfl) le_rfl

omit [Fintype V] in
lemma cycle_prune (hj : Join g T J) : ∃ Q ⊆ J, Join g T Q ∧ Model.Minimal g T Q := by
  classical
  let P := J.powerset.filter (Join g T)
  obtain ⟨Q,hq,hmin⟩ := P.exists_min_image card ⟨J, mem_filter.mpr ⟨mem_powerset_self _,hj⟩⟩
  have ⟨hQ,hj'⟩ := mem_filter.mp hq
  have hh := mem_powerset.mp hQ
  exact ⟨Q,hh,hj',fun A ha hA => eq_of_subset_of_card_le ha
    (hmin A (mem_filter.mpr ⟨mem_powerset.mpr (ha.trans hh),hA⟩))⟩

omit [Fintype V] in
/-- Put back the marginal tolls of heavy descendants omitted in the construction. -/
lemma all_heavy {H : Finset (Finset V)} (hw : ∀ C ∈ U, 0 ≤ w C)
    (dir : direction g T l U H w z J) :
    direction g T l U (U \ low g U z) w z J := by
  obtain ⟨hj,hu,onC,offC,cheap⟩ := dir
  have h : H ⊆ U \ low g U z := fun C hc => mem_sdiff.mpr ⟨hu hc,
    fun a => not_le.mpr (onC _ hc) (mem_filter.mp a).2⟩
  have hp : ∀ C ∈ U \ low g U z, 2 < mass z (g.cut C) := fun C hc =>
    lt_of_not_ge fun a => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1,a⟩)
  refine ⟨hj,sdiff_subset,hp,fun C hc hn => offC C hc (fun a => hn (h a)),?_⟩
  rw [cost_tariff,cost_tariff] at cheap ⊢
  rw [← sum_sdiff h,← sum_sdiff h (f := fun C => w C * mass z (g.cut C))]
  have e : (∑ C ∈ (U \ low g U z) \ H, w C * mass (ind J) (g.cut C)) ≤
      ∑ C ∈ (U \ low g U z) \ H, w C * mass z (g.cut C) := by
    refine sum_le_sum ?_
    intro C hc
    obtain ⟨a,n⟩ := mem_sdiff.mp hc
    have hu' := (mem_sdiff.mp a).1
    exact mul_le_mul_of_nonneg_left ((offC C hu' n).trans (hp C a).le) (hw C hu')
  linarith only [e,cheap]

include lam ht hf hl hw in
theorem rounding (hz : EJ.Feas g T z) :
    ∃ n J, Execution g T l U w (clip z) n J ∧ Join g T J ∧
      score g l U w J ≤ energy g l U w z ∧ n ≤ U.card + 1 := by
  obtain ⟨n,Q,hQ,hj,hc,hn⟩ := Interpolation.round hw
    (fun _ h => by
      obtain ⟨_,A,dir⟩ := direction_exists lam ht hf hl hw h
      exact ⟨_,A,all_heavy hw dir⟩) (clip_admissible hz)
  exact ⟨n,Q,hQ,hj,hc.trans (clip_energy _ _ hl hw),hn⟩



include lam ht hf hl hw in
theorem forest_rounding (hz : EJ.Feas g T z) :
    ∃ n J, Execution g T l U w (clip z) n J ∧ n ≤ U.card + 1 ∧
      ∃ Q ⊆ J, Join g T Q ∧ (∀ H ⊆ Q, (∀ S, Even (H ∩ g.cut S).card) → H = ∅) ∧
      score g l U w Q ≤ energy g l U w z := by
  obtain ⟨n,Q,hQ,hj,hc,hn⟩ := rounding lam ht hf hl hw hz
  obtain ⟨A,ha,hA,hm⟩ := cycle_prune hj
  exact ⟨n,Q,hQ,hn,A,ha,hA,fun _ h => hm.acyclic hA h,(score_mono hl hw ha).trans hc⟩

include lam ht hf hl hw in
theorem best_le_fractional (hb : Best g T l U w J) (hz : EJ.Feas g T z) :
    score g l U w J ≤ energy g l U w z := by
  obtain ⟨_,Q,_,hj,hc,_⟩ := rounding lam ht hf hl hw hz
  exact (hb.2 Q hj).trans hc

include lam ht hf hl hw in
theorem uniform (hz : EJ.Feas g T z) :
    ∃ J, Best g T l U w J ∧ Model.Minimal g T J ∧
      ∀ p, EJ.Feas g T p → score g l U w J ≤ energy g l U w p := by
  obtain ⟨_,_,_,hj,_,_⟩ := rounding lam ht hf hl hw hz
  obtain ⟨J,hJ,hmin⟩ := optimal_join hj hl hw
  exact ⟨J,hJ,hmin,fun _ hp => best_le_fractional lam ht hf hl hw hJ hp⟩

/-- Interface to the second estimate, using the laminar family and its
free interior directly. -/
theorem fractional_join {K W : Finset V} {c : E → ℚ} {π : V → ℚ} {F : Finset E}
    (d : Second.Data g K W c π (ind J) (ind F))
    (ht : T ⊆ K) (hj : Best g T d.reduced d.sets d.dur J)
    (lam : ∀ A ∈ d.sets, ∀ C ∈ d.sets, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hf : FreeInterior g d.sets d.reduced)
    (z : E → ℚ) (hz : ∀ e, 0 ≤ z e)
    (ho : ∀ S, oddCut T S → 1 ≤ mass z (g.cut S)) :
    d.obj (ind J) ≤ d.obj z :=
  best_le_fractional lam (fun _ hc => ((d.outside _ hc).mono_right ht).symm)
    hf d.reduced_nonneg d.dur_nonneg hj (z := z) ⟨hz,ho⟩

end PCTSP.TwinStep
