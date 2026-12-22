module

public import PCTSP.GrowthV6

@[expose] public section

/-! The partial parity correction lemma in Paper-Alternative §5.1.
Specializing the threshold argument to two heights works for every prescribed U.
No feasibility of these artificial heights for a routing LP is required. -/
namespace PCTSP.PartialParity
open Finset First
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {r : V} {c : E → ℚ} {β : V → ℚ}
    {K T : Finset V} {B : Finset E}

def heights (U : Finset V) (v : V) : ℚ := if v ∈ U then 0 else 1

omit [Fintype V] in
theorem marks_eq (K U : Finset V) : marks K (heights U) 1 = K \ U := by
  ext v
  unfold marks
  rw [mem_filter, mem_sdiff]
  by_cases hv : v ∈ U <;> simp [heights,hv]

def away (a : First.Trace g r c β K T B) : ℚ :=
  ∑ C ∈ a.fam, if r ∈ C then 0 else a.grow C

theorem total (a : First.Trace g r c β K T B) : ∑ v, a.debit v = away a := by
  unfold First.Trace.debit away
  rw [sum_comm]
  exact sum_congr rfl a.paid

def Result (a : First.Trace g r c β K T B) (U : Finset V) (I : Finset E) : Prop :=
  I ⊆ B ∧
  (∀ S : Finset V, Disjoint (K \ U) S →
    Even ((B ∩ g.cut S).card + (I ∩ g.cut S).card)) ∧
  (∑ e ∈ B, c e) + (∑ e ∈ I, c e) + 2 * ∑ v ∈ univ \ K, β v ≤
    2 * away a + 2 * ∑ v ∈ U, β v

theorem charge (a : First.Trace g r c β K T B) (U : Finset V) :
    (∑ v, a.debit v * rate K (heights U) 1 v) + 2 * ∑ v ∈ univ \ K, β v ≤
    2 * away a + 2 * ∑ v ∈ U, β v := by
  have ht : ∑ v ∈ U, β v = ∑ v, if v ∈ U then β v else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have ho : ∑ v ∈ univ \ K, β v = ∑ v, if v ∈ K then 0 else β v := by
    rw [show univ \ K = univ.filter (fun v => v ∉ K) by ext; simp, sum_filter]
    simp
  rw [← total a, ht, ho, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have hb : a.debit v ≤ β v := a.budget v
  have hn : 0 ≤ a.debit v := sum_nonneg fun C hC => a.positive C hC v
  by_cases h : v ∈ K
  · by_cases hu : v ∈ U <;> simp [rate,heights,h,hu] <;> linarith
  · have hs : a.debit v = β v := a.spent v h
    by_cases hu : v ∈ U <;> simp [rate,h,hu] <;> linarith

theorem of_copies (a : First.Trace g r c β K T B) {U : Finset V}
    (hr : r ∉ U) (p : Copies a (marks K (heights U) 1)) : Result a U p.I := by
  have hr' : r ∈ marks K (heights U) 1 := by
    rw [marks_eq]
    exact mem_sdiff.mpr ⟨a.root,hr⟩
  refine ⟨p.sub,?_,(add_le_add_left (GrowthV6.per_threshold a p hr') _).trans (charge a U)⟩
  intro S h
  rw [← marks_eq] at h
  have he := (a.parity S).trans (p.parity S h).symm
  rw [Nat.even_iff]
  omega

/-- All cuts away from the remaining roots have even degree in B + I.
In particular, this holds for the singleton cut of every vertex of U. -/
theorem partial_parity (a : First.Trace g r c β K T B)
    (U : Finset V) (hU : U ⊆ K \ {r}) : ∃ I, Result a U I := by
  have hr : r ∉ U := fun h => (mem_sdiff.mp (hU h)).2 (mem_singleton_self _)
  have hr' : r ∈ marks K (heights U) 1 := by
    rw [marks_eq]
    exact mem_sdiff.mpr ⟨a.root,hr⟩
  obtain ⟨p⟩ := selectCopies a (filter_subset _ _) hr'
  exact ⟨p.I,of_copies a hr p⟩

end PCTSP.PartialParity
