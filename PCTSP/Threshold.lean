module

public import PCTSP.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
Finite uniform thresholds. Right endpoints are used: an interval of
length b-a gives weight b-a to b. In particular a vertex with height b
is low with total weight exactly 1-b, including at the endpoints 0,1.
-/

namespace PCTSP.First
open Finset

private theorem weights_aux (Q : Finset ℚ) (h1 : 1 ∈ Q) (hQ : ∀ t ∈ Q, t ≤ 1)
    (n : ℕ) (a : ℚ) (ha : a ≤ 1) (size : (Q.filter (a < ·)).card ≤ n) :
    ∃ w : ℚ → ℚ, (∀ t, 0 ≤ w t) ∧ (∀ t, t ≤ a → w t = 0) ∧
      (∑ t ∈ Q, w t) = 1 - a ∧
      ∀ b ∈ Q, a ≤ b → (∑ t ∈ Q, if b < t then w t else 0) = 1 - b := by
  induction n generalizing a with
  | zero =>
    have : a = 1 := by
      by_contra he
      have h : (Q.filter (a < ·)).Nonempty := ⟨1, mem_filter.mpr ⟨h1, lt_of_le_of_ne ha he⟩⟩
      exact (not_le_of_gt (card_pos.mpr h)) size
    subst a
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp, fun b hb h => ?_⟩
    simp [le_antisymm (hQ b hb) h]
  | succ n ih =>
    rcases ha.eq_or_lt with he | hl
    · subst a
      refine ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp, fun b hb h => ?_⟩
      simp [le_antisymm (hQ b hb) h]
    let A := Q.filter (a < ·)
    have hA : A.Nonempty := ⟨1, mem_filter.mpr ⟨h1, hl⟩⟩
    let m := A.min' hA
    obtain ⟨hm, ham⟩ := mem_filter.mp (A.min'_mem hA)
    change m ∈ Q at hm
    change a < m at ham
    have small : (Q.filter (m < ·)).card ≤ n := by
      have hsub : Q.filter (m < ·) ⊂ A := by
        refine ⟨fun t ht => ?_, fun h => ?_⟩
        · obtain ⟨htQ, hmt⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨htQ, lt_trans ham hmt⟩
        · exact lt_irrefl m (mem_filter.mp (h (A.min'_mem hA))).2
      exact Nat.le_of_lt_succ (lt_of_lt_of_le (card_lt_card hsub) size)
    obtain ⟨w, hw, hw0, hw1, hw2⟩ := ih m (hQ m hm) small
    let w' := fun t => (if m = t then m - a else 0) + w t
    have low (t : ℚ) (ht : t ≤ a) : w' t = 0 := by
      have ht' : t < m := lt_of_le_of_lt ht ham
      simp [w', ne_of_gt ht', hw0 t ht'.le]
    have total : (∑ t ∈ Q, w' t) = 1 - a := by
      simp only [w', sum_add_distrib, sum_ite_eq, ite_eq_left hm, hw1]
      ring
    refine ⟨w', fun t => add_nonneg ?_ (hw t), low, total, fun b hb hab => ?_⟩
    · split
      · exact sub_nonneg.mpr ham.le
      · exact le_rfl
    rcases hab.eq_or_lt with h | h
    · subst b
      rw [← total]
      exact sum_congr rfl fun t _ => by
        split
        · rfl
        · exact (low t (by linarith)).symm
    have hmb : m ≤ b := A.min'_le b (mem_filter.mpr ⟨hb, h⟩)
    rw [← hw2 b hb hmb]
    refine sum_congr rfl fun t _ => ?_
    by_cases hbt : b < t
    · simp [w', ne_of_lt (lt_of_le_of_lt hmb hbt)]
    · simp [hbt]

theorem thresholds {V : Type} [Fintype V] (y : V → ℚ)
    (lo : ∀ v, 0 ≤ y v) (hi : ∀ v, y v ≤ 1) :
    ∃ (Q : Finset ℚ) (w : ℚ → ℚ), (∀ t ∈ Q, t ≤ 1) ∧ (∀ t, 0 ≤ w t) ∧
      (∑ t ∈ Q, w t) = 1 ∧ ∀ v, (∑ t ∈ Q, if y v < t then w t else 0) = 1 - y v := by
  let Q := insert 1 (univ.image y)
  have hQ (t : ℚ) (ht : t ∈ Q) : t ≤ 1 := by
    rcases mem_insert.mp ht with rfl | h
    · exact le_rfl
    obtain ⟨v, _, rfl⟩ := mem_image.mp h
    exact hi v
  obtain ⟨w, hw, _, hw1, hw2⟩ := weights_aux Q (mem_insert_self _ _) hQ Q.card 0
    (by norm_num) (card_filter_le _ _)
  exact ⟨Q, w, hQ, hw, by simpa using hw1,
    fun v => hw2 (y v) (mem_insert_of_mem (mem_image_of_mem y (mem_univ v))) (lo v)⟩

end PCTSP.First
