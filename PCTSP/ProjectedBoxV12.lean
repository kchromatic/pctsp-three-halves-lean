module

public import PCTSP.ProjectedGradientV12

@[expose] public section

/-! The nearby price box (Appendix C). This module gives the coordinate
and fixed-ancestor argument before invoking any graph optimization. -/
namespace PCTSP.ProjectedBoxV12
open Finset
variable {V : Type} [DecidableEq V]

variable (U : Finset (Finset V)) (p c : Finset V → ℚ) (Δ : ℚ)

def radius : ℚ := U.card * Δ / 2

def Fixed (A : Finset V) : Prop :=
  ∃ C ∈ U, C ⊂ A ∧ radius U Δ < p C

noncomputable def lower (A : Finset V) : ℚ := by
  classical
  exact if Fixed U p Δ A then min (c A) (p A+Δ/2) else max 0 (p A-radius U Δ)

noncomputable def upper (A : Finset V) : ℚ := by
  classical
  exact if Fixed U p Δ A then min (c A) (p A+Δ/2) else min (c A) (p A+radius U Δ)

noncomputable def pick (g : Finset V → ℚ) (A : Finset V) : ℚ :=
  if 0 ≤ g A then upper U p c Δ A else lower U p c Δ A

variable {U p c Δ}
variable (hr : 0 < U.card) (hΔ : 0 < Δ)
variable (hp : ∀ A ∈ U, 0 ≤ p A ∧ p A ≤ c A)

include hr hΔ in
lemma rge : Δ/2 ≤ radius U Δ := by
  have hh : (1 : ℚ) ≤ U.card := by exact_mod_cast hr
  unfold radius
  nlinarith
include hr hΔ in
lemma rnn : 0 ≤ radius U Δ := le_trans (by linarith) (rge hr hΔ)

include hΔ hp in
lemma lower_nn (A : Finset V) (hA : A ∈ U) :
    0 ≤ lower U p c Δ A := by
  unfold lower
  split
  · exact le_min ((hp A hA).1.trans (hp A hA).2) (by linarith [(hp A hA).1])
  · exact le_max_left _ _

lemma upper_le_cap (A : Finset V) : upper U p c Δ A ≤ c A := by
  unfold upper
  split <;> exact min_le_left _ _

include hr hΔ hp in
lemma lower_le_upper (A : Finset V) (hA : A ∈ U) :
    lower U p c Δ A ≤ upper U p c Δ A := by
  classical
  by_cases h : Fixed U p Δ A
  · simp [lower,upper,h]
  · rw [lower,if_neg h,upper,if_neg h]
    have hn := rnn hr hΔ
    have hh := hp A hA
    exact max_le (le_min (hh.1.trans hh.2) (by linarith [hh.1]))
      (le_min (by linarith [hh.2]) (by linarith))

lemma fixed_eq {A : Finset V} (h : Fixed U p Δ A) :
    lower U p c Δ A = upper U p c Δ A := by simp [lower,upper,h]

include hr hΔ hp in
lemma interval_near {A : Finset V} (hA : A ∈ U) {q : ℚ}
    (ha : lower U p c Δ A ≤ q) (hb : q ≤ upper U p c Δ A) :
    |p A-q| ≤ radius U Δ := by
  rw [abs_le]
  have hR := rge hr hΔ
  have hh := hp A hA
  by_cases h : Fixed U p Δ A
  · rw [lower,if_pos h] at ha
    rw [upper,if_pos h] at hb
    have hl := le_min hh.2 (by linarith : p A ≤ p A+Δ/2)
    have hu := min_le_right (c A) (p A+Δ/2)
    constructor <;> linarith
  · rw [lower,if_neg h] at ha
    rw [upper,if_neg h] at hb
    have hl := le_max_right 0 (p A-radius U Δ)
    have hu := min_le_right (c A) (p A+radius U Δ)
    constructor <;> linarith

include hr hΔ hp in
lemma pick_interval (g : Finset V → ℚ) (A : Finset V) (hA : A ∈ U) :
    lower U p c Δ A ≤ pick U p c Δ g A ∧
      pick U p c Δ g A ≤ upper U p c Δ A := by
  unfold pick
  split
  · exact ⟨lower_le_upper hr hΔ hp A hA,le_rfl⟩
  · exact ⟨le_rfl,lower_le_upper hr hΔ hp A hA⟩

lemma fixing_ancestor {A C : Finset V} (hC : C ∈ U) (hCA : C ⊂ A)
    (h : Fixed U p Δ C ∨ radius U Δ < p C) : Fixed U p Δ A := by
  rcases h with ⟨B,hB,hBC,hBp⟩ | hBp
  · exact ⟨B,hB,hBC.trans hCA,hBp⟩
  · exact ⟨C,hC,hCA,hBp⟩

lemma positive_lower_ancestor {A C : Finset V} (hC : C ∈ U) (hCA : C ⊂ A)
    (h : 0 < lower U p c Δ C) : Fixed U p Δ A := by
  by_cases hC' : Fixed U p Δ C
  · exact fixing_ancestor hC hCA (Or.inl hC')
  · rw [lower,if_neg hC',lt_max_iff] at h
    exact fixing_ancestor hC hCA (Or.inr (by linarith [h.resolve_left (lt_irrefl _)]))

/-- If A is fixed, it has an unfixed proper descendant whose p exceeds R. -/
lemma minimal_high_descendant {A : Finset V} (hA : Fixed U p Δ A) :
    ∃ C ∈ U, C ⊂ A ∧ radius U Δ < p C ∧ ¬ Fixed U p Δ C := by
  classical
  obtain ⟨C,hC,hCA,hCp⟩ := hA
  let S := U.filter fun C => C ⊂ A ∧ radius U Δ < p C
  obtain ⟨B,hB,hmin⟩ := S.exists_min_image card ⟨C,mem_filter.mpr ⟨hC,hCA,hCp⟩⟩
  obtain ⟨hBU,hBA,hBp⟩ := mem_filter.mp hB
  refine ⟨B,hBU,hBA,hBp,?_⟩
  rintro ⟨Q,hQU,hQB,hQp⟩
  have hh := hmin Q (mem_filter.mpr ⟨hQU,hQB.trans hBA,hQp⟩)
  exact (not_le_of_gt (card_lt_card hQB)) hh

noncomputable def gain (U : Finset (Finset V)) (p c : Finset V → ℚ) (Δ : ℚ) (g : Finset V → ℚ) (A : Finset V) : ℚ :=
  (pick U p c Δ g A - p A)*g A

variable (g : Finset V → ℚ)

include hr hΔ hp in
lemma gain_unfixed_nn {A : Finset V} (hA : A ∈ U) (h : ¬ Fixed U p Δ A) :
    0 ≤ gain U p c Δ g A := by
  have hR := rnn hr hΔ
  have hh := hp A hA
  unfold gain pick
  split
  · rw [upper,if_neg h]
    exact mul_nonneg (sub_nonneg.mpr (le_min hh.2 (by linarith))) ‹0 ≤ g A›
  · rw [lower,if_neg h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (max_le hh.1 (by linarith)))
      (le_of_not_ge ‹¬ 0 ≤ g A›)

include hΔ hp in
lemma gain_fixed {A : Finset V} (hA : A ∈ U) (h : Fixed U p Δ A) :
    0 ≤ pick U p c Δ g A-p A ∧ pick U p c Δ g A-p A ≤ Δ/2 := by
  have hh := hp A hA
  have hq : pick U p c Δ g A = min (c A) (p A+Δ/2) := by
    unfold pick
    split <;> simp [upper,lower,h]
  rw [hq]
  have hl := le_min hh.2 (by linarith : p A ≤ p A+Δ/2)
  have hu := min_le_right (c A) (p A+Δ/2)
  constructor <;> linarith

include hr hΔ hp in
lemma gain_ge_neg {A : Finset V} (hA : A ∈ U) (hg : -2 ≤ g A) :
    -Δ ≤ gain U p c Δ g A := by
  by_cases h : Fixed U p Δ A
  · have hh := gain_fixed hΔ hp g hA h
    unfold gain
    nlinarith [mul_nonneg hh.1 (show 0 ≤ g A+2 by linarith)]
  · exact (by linarith : -Δ ≤ 0).trans (gain_unfixed_nn hr hΔ hp g hA h)

include hr hΔ hp in
/-- The first case of the near-box argument, where a fixed region is missed. -/
lemma gain_missed {A : Finset V} (hA : Fixed U p Δ A)
    (hmiss : ∀ C ∈ U, C ⊂ A → g C = -2)
    (hg : ∀ C ∈ U, -2 ≤ g C) :
    Δ ≤ ∑ C ∈ U, gain U p c Δ g C := by
  obtain ⟨C,hC,hCA,hCp,hCfix⟩ := minimal_high_descendant hA
  have hgC := hmiss C hC hCA
  have hone : gain U p c Δ g C = U.card * Δ := by
    rw [gain,pick,if_neg (by linarith : ¬ 0 ≤ g C),lower,if_neg hCfix,
      max_eq_right (by linarith),hgC]
    unfold radius
    ring
  have hother : ∑ B ∈ U.erase C, -Δ ≤ ∑ B ∈ U.erase C, gain U p c Δ g B :=
    sum_le_sum (fun B hB => gain_ge_neg hr hΔ hp g (mem_of_mem_erase hB) (hg B (mem_of_mem_erase hB)))
  rw [sum_const,card_erase_of_mem hC,nsmul_eq_mul] at hother
  have hn : (0 : ℕ) < U.card := card_pos.mpr ⟨C,hC⟩
  rw [Nat.cast_sub (show 1 ≤ U.card by omega),Nat.cast_one] at hother
  rw [← sum_erase_add _ _ hC,hone]
  linarith

include hr hΔ hp in
lemma gain_not_missed
    (hnomiss : ∀ A ∈ U, Fixed U p Δ A → 0 ≤ g A)
    (hgap : ∀ A ∈ U, g A ≤ -2 ∨ g A = 0 ∨ 2 ≤ g A) :
    (∑ A ∈ U, c A * max (g A) 0) ≤ (∑ A ∈ U, pick U p c Δ g A * g A) ∨
      Δ ≤ ∑ A ∈ U, gain U p c Δ g A := by
  classical
  by_cases h : ∀ A ∈ U, c A * max (g A) 0 ≤ pick U p c Δ g A * g A
  · exact Or.inl (sum_le_sum h)
  · push_neg at h
    obtain ⟨A,hA,hstrict⟩ := h
    have hall : ∀ C ∈ U, 0 ≤ gain U p c Δ g C := by
      intro C hC
      by_cases hfix : Fixed U p Δ C
      · exact mul_nonneg (gain_fixed hΔ hp g hC hfix).1 (hnomiss C hC hfix)
      · exact gain_unfixed_nn hr hΔ hp g hC hfix
    have hex : Δ ≤ gain U p c Δ g A := by
      have hR := rge hr hΔ
      rcases hgap A hA with hneg|hzero|hpos
      · have hnot : ¬ Fixed U p Δ A := by
          intro hfix
          linarith [hnomiss A hA hfix]
        have hs : ¬ 0 ≤ g A := by linarith
        have hlow : 0 < lower U p c Δ A := by
          rw [max_eq_right (by linarith : g A ≤ 0),mul_zero,pick,if_neg hs] at hstrict
          by_contra! h
          have hh := mul_nonneg_of_nonpos_of_nonpos h (show g A ≤ 0 by linarith)
          linarith
        rw [lower,if_neg hnot,lt_max_iff] at hlow
        have hh : 0 < p A - radius U Δ := hlow.resolve_left (lt_irrefl _)
        rw [gain,pick,if_neg hs,lower,if_neg hnot,max_eq_right hh.le]
        nlinarith [mul_nonneg (show 0 ≤ radius U Δ by linarith)
          (show 0 ≤ -g A-2 by linarith)]
      · simp [hzero] at hstrict
      · have hs : 0 ≤ g A := by linarith
        have hcap : upper U p c Δ A < c A := by
          rw [max_eq_left hs,pick,if_pos hs] at hstrict
          by_contra! hn
          exact (not_le_of_gt hstrict) (mul_le_mul_of_nonneg_right hn hs)
        have hinc : Δ/2 ≤ upper U p c Δ A - p A := by
          by_cases hfix : Fixed U p Δ A
          · rw [upper,if_pos hfix] at hcap ⊢
            have hh : p A+Δ/2 < c A := by
              rcases le_total (p A+Δ/2) (c A) with ht|ht
              · rw [min_eq_right ht] at hcap
                exact hcap
              · rw [min_eq_left ht] at hcap
                exact (lt_irrefl _ hcap).elim
            rw [min_eq_right hh.le]
            linarith
          · rw [upper,if_neg hfix] at hcap ⊢
            have hh : p A+radius U Δ < c A := by
              rcases le_total (p A+radius U Δ) (c A) with ht|ht
              · rw [min_eq_right ht] at hcap
                exact hcap
              · rw [min_eq_left ht] at hcap
                exact (lt_irrefl _ hcap).elim
            rw [min_eq_right hh.le]
            linarith
        rw [gain,pick,if_pos hs]
        nlinarith [mul_nonneg (show 0 ≤ upper U p c Δ A-p A by linarith)
          (show 0 ≤ g A-2 by linarith)]
    exact Or.inr (hex.trans (single_le_sum (fun C hC => hall C hC) hA))

end PCTSP.ProjectedBoxV12
