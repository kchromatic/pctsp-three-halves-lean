module

public import Uniform.Frontier.AlternativeMargin
public import Uniform.Frontier.AlternativeMatrix

@[expose] public section


/-!
# Polynomial-margin strict alternative for the schedule feasibility solver

All rows of the strict system, including dummy rows, have values between
one and an explicitly bounded power of two.  The normalization proof and
the fractional-part argument use real numbers only in the completeness
proof. The signed input matrix and the stopping budget are computable.
-/

namespace WTAP.Time.Alternative
open Finset Schedule
open scoped Classical
noncomputable section

namespace Margin
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Variables are the common lower bound, two nonnegative parts of a
dual vector, and one nonnegative slack per inequality. -/
abbrev Aux (X Y : Type) := Option ((Y ⊕ Y) ⊕ X)

def kernel (M : X → Y → ℤ) (i : X) : Aux X Y → ℤ
  | none => -1
  | some (.inl (.inl j)) => M i j
  | some (.inl (.inr j)) => -M i j
  | some (.inr k) => if i = k then -1 else 0

def decode (z : Aux X Y → ℝ) (j : Y) : ℝ :=
  z (some (.inl (.inl j))) - z (some (.inl (.inr j)))

omit [Fintype X] [Fintype Y] in
theorem kernel_bound {M : X → Y → ℤ} {B : ℕ} (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (i : X) (j : Aux X Y) : (kernel M i j).natAbs ≤ 2^B := by
  have hh : 1 ≤ (2:ℕ)^B := Nat.one_le_pow _ _ (by decide)
  rcases j with _|((j|j)|k)
  · simpa [kernel] using hh
  · exact hm i j
  · simpa [kernel] using hm i j
  · by_cases h : i = k <;> simp [kernel,h,hh]

theorem expand (M : X → Y → ℤ) (z : Aux X Y → ℝ) (i : X) :
    lin (kernel M) z i =
    (∑ j, (M i j : ℝ) * decode z j) - z none - z (some (.inr i)) := by
  unfold lin
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [kernel,decode,mul_sub,sum_sub_distrib,Int.cast_neg,Int.cast_one,neg_mul,
    one_mul,sum_neg_distrib,Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,
    ite_true]
  ring

def initial (M : X → Y → ℤ) (v : Y → ℝ) (r : ℝ) : Aux X Y → ℝ
  | none => r
  | some (.inl (.inl j)) => max (v j) 0
  | some (.inl (.inr j)) => max (-v j) 0
  | some (.inr i) => (∑ j, (M i j : ℝ) * v j) - r

omit [Fintype X] in
theorem decode_initial (M : X → Y → ℤ) (v : Y → ℝ) (r : ℝ) :
    decode (initial M v r) = v := by
  ext j
  rcases le_total (v j) 0 with h|h
  · simp [decode,initial,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  · simp [decode,initial,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]

theorem normalize [Nonempty X] (M : X → Y → ℤ) (v : Y → ℝ)
    (hv : ∀ i, 0 < ∑ j, (M i j : ℝ) * v j) :
    ∃ z, Normal (kernel M) none z := by
  obtain ⟨i,_,hmin⟩ := univ.exists_min_image (fun i => ∑ j, (M i j : ℝ) * v j)
    univ_nonempty
  let r := ∑ j, (M i j : ℝ) * v j
  let z := initial M v r
  have hr : 0 < r := hv i
  have hz (a : Aux X Y) : 0 ≤ z a := by
    rcases a with _|((j|j)|k)
    · exact hr.le
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact sub_nonneg.mpr (hmin k (mem_univ _))
  have hk (j : X) : lin (kernel M) z j = 0 := by
    rw [expand]
    unfold z
    rw [decode_initial]
    exact sub_self _
  let D := ∑ j, z j
  have hd : 0 < D := sum_pos' (fun j _ => hz j) ⟨none,mem_univ _,hr⟩
  refine ⟨fun j => D⁻¹ * z j,fun j => mul_nonneg (inv_nonneg.mpr hd.le) (hz j),
    ?_,fun j => ?_,mul_pos (inv_pos.mpr hd) hr⟩
  · rw [← mul_sum]
    exact inv_mul_cancel₀ hd.ne'
  · rw [lin_scale,hk,mul_zero]

theorem quantitative [Nonempty X] {M : X → Y → ℤ} {B : ℕ}
    (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (v : Y → ℝ) (hv : ∀ i, 0 < ∑ j, (M i j : ℝ) * v j) :
    ∃ u : Y → ℝ, ∀ i, 1 ≤ ∑ j, (M i j : ℝ) * u j ∧
      ∑ j, (M i j : ℝ) * u j ≤ (2:ℝ)^exponent (Aux X Y) X B := by
  obtain ⟨z,hz⟩ := normalize M v hv
  obtain ⟨y,hy,hpos⟩ := margin (kernel_bound hm) hz
  let D := (2:ℝ)^exponent (Aux X Y) X B
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨fun j => D * decode y j,fun i => ?_⟩
  have hi : ∑ j, (M i j : ℝ) * decode y j = y none + y (some (.inr i)) := by
    have hh := hy.2.2.1 i
    rw [expand] at hh
    linarith only [hh]
  have hsum : y none + y (some (.inr i)) ≤ 1 := by
    have hh := hy.2.1
    rw [Fintype.sum_option] at hh
    rw [← hh]
    exact add_le_add le_rfl (single_le_sum (f:=fun a => y (some a))
      (fun a _ => hy.1 _) (mem_univ _))
  have he : ∑ j, (M i j : ℝ) * (D * decode y j) = D * (y none + y (some (.inr i))) := by
    rw [← hi,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [he]
  exact ⟨hpos.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hy.1 _)) hd),
    mul_le_of_le_one_right hd hsum⟩

end Margin

variable {I J : Type} [Fintype I] [Fintype J]

/-- If the binary LP is infeasible, the strict alternative has a
solution whose coordinate ratios use only polynomially many bits. -/
theorem bounded (A : System I J) {B : ℕ} (hsize : A.Size B)
    (h : ¬ ∃ x, A.feasible x) :
    ∃ v : Option J → ℝ, ∀ i, 1 ≤ ∑ j, (matrix A i j : ℝ) * v j ∧
      ∑ j, (matrix A i j : ℝ) * v j ≤ (2:ℝ)^budget I J B := by
  obtain ⟨v,hv⟩ := qualitative A h
  have he : Margin.exponent (Margin.Aux (Option I) (Option J)) (Option I) B = budget I J B := by
    simp only [Margin.exponent,Margin.width,Margin.Aux,budget,Fintype.card_option,Fintype.card_sum]
    ring
  rw [← he]
  exact Margin.quantitative (matrix_bound A hsize) v hv

#print axioms bounded

end
end WTAP.Time.Alternative

