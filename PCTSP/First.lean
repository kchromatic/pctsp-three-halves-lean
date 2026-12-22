module

public import PCTSP.FirstPrice
public import PCTSP.Threshold

@[expose] public section

/-!
The first estimate (Lemma 2.1). Build the missing-parity supplement
as the average of subsets of the first tree, and subtract the x-weighted
growth load. Only structural growth/scan facts are input to this estimate.
-/

namespace PCTSP.First
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {r : V} {c x : E → ℚ} {β y : V → ℚ}
         {K T : Finset V} {B : Finset E}

def mix (Q : Finset ℚ) (w : ℚ → ℚ) (I : ℚ → Finset E) (e : E) :=
  ∑ t ∈ Q, if e ∈ I t then w t else 0

variable {Q : Finset ℚ} {w : ℚ → ℚ} {I : ℚ → Finset E}

omit [Fintype E] in
lemma mix_mass (Q : Finset ℚ) (w : ℚ → ℚ) (I : ℚ → Finset E) (D : Finset E) :
    mass (mix Q w I) D = ∑ t ∈ Q, w t * ((I t ∩ D).card : ℚ) := by
  unfold mass mix
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, nsmul_eq_mul, mul_comm]

lemma mix_cost (Q : Finset ℚ) (w : ℚ → ℚ) (I : ℚ → Finset E) (c : E → ℚ) :
    cost c (mix Q w I) = ∑ t ∈ Q, w t * ∑ e ∈ I t, c e := by
  unfold cost mix
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun e _ => mul_comm _ _

omit [Fintype V] in
theorem cover
    (hcut : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ mass x (g.cut S))
    (hw : ∀ t, 0 ≤ w t)
    (tail : ∀ v, (∑ t ∈ Q, if y v < t then w t else 0) = 1 - y v)
    (parity : ∀ t ∈ Q, ∀ S : Finset V, Disjoint (marks K y t) S →
      (I t ∩ g.cut S).card % 2 = (T ∩ S).card % 2)
    (S : Finset V) (hs : r ∉ S) (ho : oddCut T S) :
    1 ≤ mass (fun e => x e / 2 + mix Q w I e) (g.cut S) := by
  obtain ⟨k, hk⟩ := ho
  have hne : S.Nonempty := by
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (T ∩ S).card by omega)
    exact ⟨v, (mem_inter.mp hv).2⟩
  obtain ⟨v, hv, hmax⟩ := exists_max_image S y hne
  have hlow : 1 - y v ≤ mass (mix Q w I) (g.cut S) := by
    rw [mix_mass, ← tail v]
    refine sum_le_sum fun t ht => ?_
    by_cases h : y v < t
    · have hd : Disjoint (marks K y t) S := by
        refine disjoint_left.mpr fun u hu hus => ?_
        exact (not_le_of_gt h) (le_trans (mem_filter.mp hu).2 (hmax u hus))
      have hp := parity t ht S hd
      have h1 : (1:ℚ) ≤ ((I t ∩ g.cut S).card : ℚ) := by
        exact_mod_cast (show 1 ≤ (I t ∩ g.cut S).card by omega)
      rw [ite_eq_left h]
      exact le_mul_of_one_le_right (hw t) h1
    rw [ite_eq_right h]
    exact mul_nonneg (hw t) (Nat.cast_nonneg _)
  have hc := hcut S hs v hv
  unfold mass at hc hlow ⊢
  rw [sum_add_distrib, ← sum_div]
  linarith

omit [Fintype V] in
/-- Average the per-payer rate. -/
theorem meanRate (total : (∑ t ∈ Q, w t) = 1)
    (tail : ∀ v, (∑ t ∈ Q, if y v < t then w t else 0) = 1 - y v)
    (K : Finset V) (v : V) :
    (∑ t ∈ Q, w t * rate K y t v) = if v ∈ K then 4 - 2 * y v else 0 := by
  by_cases hv : v ∈ K
  · have per (t : ℚ) : w t * rate K y t v =
        w t * 2 + (if y v < t then w t else 0) * 2 := by
      by_cases h : y v < t <;> simp [rate, hv, h]
      ring
    simp_rw [per]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, total, tail v, ite_eq_left hv]
    ring
  simp [rate, hv]

theorem meanCost (b : V → ℚ)
    (hw : ∀ t, 0 ≤ w t) (total : (∑ t ∈ Q, w t) = 1)
    (tail : ∀ v, (∑ t ∈ Q, if y v < t then w t else 0) = 1 - y v)
    (charge : ∀ t ∈ Q, (∑ e ∈ B, c e) + (∑ e ∈ I t, c e) ≤
      ∑ v, b v * rate K y t v) :
    (∑ e ∈ B, c e) + cost c (mix Q w I) ≤
      ∑ v, b v * (if v ∈ K then 4 - 2 * y v else 0) := by
  have h := sum_le_sum (s := Q) fun t ht => mul_le_mul_of_nonneg_left (charge t ht) (hw t)
  simp only [mul_add, sum_add_distrib, ← sum_mul, total, one_mul] at h
  rw [mix_cost]
  refine le_trans h ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [← meanRate total tail K v, mul_sum]
  exact sum_le_sum fun t _ => le_of_eq (mul_left_comm _ _ _)


variable (tree : Trace g r c β K T B)

/-- Weak dual bound: the LP pays at least twice each payer's height per
unit of time spent. The free base contribution is nonnegative. -/
theorem weightedLoad (hx : ∀ e, 0 ≤ x e)
    (hcut : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ mass x (g.cut S)) :
    (∑ v, tree.debit v * (2 * y v)) ≤ cost c x := by
  calc
    _ ≤ ∑ C ∈ tree.fam, tree.grow C * mass x (g.cut C) := by
      simp only [Trace.debit, sum_mul]
      rw [sum_comm]
      refine sum_le_sum fun C hC => ?_
      have hp := tree.paid C hC
      by_cases hr : r ∈ C
      · rw [ite_eq_left hr] at hp
        have h0 (v : V) : tree.pay C v = 0 := by
          apply le_antisymm _ (tree.positive C hC v)
          rw [← hp]
          exact single_le_sum (fun u _ => tree.positive C hC u) (mem_univ v)
        simp only [h0, zero_mul, sum_const_zero]
        exact mul_nonneg (tree.nonneg C hC) (sum_nonneg fun e _ => hx e)
      rw [ite_eq_right hr] at hp
      rw [← hp, sum_mul]
      refine sum_le_sum fun v _ => ?_
      rcases (tree.positive C hC v).eq_or_lt with hv | hv
      · simp [← hv]
      exact mul_le_mul_of_nonneg_left (hcut C hr v (tree.member C hC v hv)) hv.le
    _ = ∑ e, (∑ C ∈ tree.fam, if e ∈ g.cut C then tree.grow C else 0) * x e := by
      simp only [sum_mul, ite_mul, zero_mul]
      rw [sum_comm (s := univ)]
      refine sum_congr rfl fun C _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, mass, mul_sum]
    _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (tree.load e) (hx e)

include tree in
/-- Lemma 2.1, with support of the supplement and feasibility on all
odd shores away from the root (the convention used by the LP). -/
theorem supplement
    (hx : ∀ e, 0 ≤ x e) (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ v, y v ≤ 1) (hyr : y r = 1)
    (hcut : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ mass x (g.cut S)) :
    ∃ u : E → ℚ, (∀ e, 0 ≤ u e) ∧ (∀ e ∉ B, u e = 0) ∧
      (∀ S : Finset V, r ∉ S → oddCut T S →
        1 ≤ mass (fun e => x e / 2 + u e) (g.cut S)) ∧
      (∑ e ∈ B, c e) + cost c u ≤ cost c x +
        ∑ v, if v ∈ K then 4 * (1 - y v) * β v else -(2 * y v * β v) := by
  obtain ⟨Q, w, hQ, hw, htotal, htail⟩ := thresholds y hy0 hy1
  obtain ⟨I, hi⟩ := Classical.skolem.mp (oneThreshold tree hyr)
  refine ⟨mix Q w I, ?_, ?_, ?_, ?_⟩
  · intro e
    exact sum_nonneg fun t _ => by split <;> [exact hw t; exact le_rfl]
  · intro e he
    exact sum_eq_zero fun t ht => ite_eq_right (fun h => he ((hi t (hQ t ht)).1 h))
  · exact cover hcut hw htail fun t ht => (hi t (hQ t ht)).2.1
  · refine le_trans (meanCost tree.debit hw htotal htail
      (fun t ht => (hi t (hQ t ht)).2.2)) ?_
    refine le_trans ?_ (add_le_add (weightedLoad tree hx hcut) le_rfl)
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases hv : v ∈ K
    · rw [ite_eq_left hv, ite_eq_left hv]
      have hbudget : tree.debit v ≤ β v := tree.budget v
      have hh := mul_le_mul_of_nonneg_left hbudget (sub_nonneg.mpr (hy1 v))
      linarith
    · have hbudget : tree.debit v = β v := tree.spent v hv
      rw [ite_eq_right hv, ite_eq_right hv, hbudget]
      exact le_of_eq (by ring)

end PCTSP.First
