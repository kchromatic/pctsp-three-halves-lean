module

public import PCTSP.RationalEllipsoidDirectionV12
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace PCTSP.RationalEllipsoid
open Matrix
open scoped BigOperators

def initShape (m : ℕ) : Mat m := (2*(m:ℚ)) • 1

theorem init_det {m : ℕ} (hm : 0 < m) : (initShape m).det ≠ 0 := by
  simp [initShape,ne_of_gt (show (0:ℚ)<m by positivity)]

/-- Initial box [0,2]^m is contained in the stated initial rational ellipsoid. -/
theorem initial_contains {m : ℕ} (hm : 0 < m) (x : Vec m)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2) : ellipsoid 0 (initShape m) x := by
  have hm' : (0:ℚ)<m := by positivity
  have h1 : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hne : 2*(m:ℚ) ≠ 0 := by positivity
  refine ⟨(2*(m:ℚ))⁻¹ • x, ?_, ?_⟩
  · unfold ball
    rw [theta_smul]
    have hθ : theta x ≤ 4*(m:ℚ) := by
      unfold theta dotProduct
      calc
        _ ≤ ∑ _i : Fin m, (4:ℚ) := by
          apply Finset.sum_le_sum
          intro i _
          nlinarith [(hx i).1, (hx i).2, mul_nonneg (hx i).1 (sub_nonneg.mpr (hx i).2)]
        _ = _ := by simp [nsmul_eq_mul]; ring
    calc
      _ ≤ ((2*(m:ℚ))⁻¹)^2*(4*(m:ℚ)) := mul_le_mul_of_nonneg_left hθ (sq_nonneg _)
      _ = 1/(m:ℚ) := by field_simp; ring
      _ ≤ 1 := (div_le_iff₀ hm').mpr (by simpa using h1)
  · rw [initShape,smul_mulVec,one_mulVec,← mul_smul,mul_inv_cancel₀ hne,one_smul,zero_add]

/-- Nonsingularity and a nonzero separating normal guarantee a nonzero transformed direction. -/
theorem normal_nonzero {m : ℕ} (A : Mat m) (h : Vec m) (hA : A.det ≠ 0) (hh : h ≠ 0) :
    Aᵀ *ᵥ h ≠ 0 := by
  have hu : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr (isUnit_iff_ne_zero.mpr (by simpa using hA))
  intro hz
  apply hh
  exact Matrix.mulVec_injective_of_isUnit hu (by simpa using hz)

/-- The maximum of coordinate absolute values commutes with positive scaling. -/
theorem normalMax_pos_smul {m : ℕ} (hm : 0<m) (k : ℚ) (hk : 0<k) (b : Vec m) :
    normalMax (k • b) = k*normalMax b := by
  obtain ⟨h1,i,hi⟩ := normalMax_spec hm b
  obtain ⟨h2,j,hj⟩ := normalMax_spec hm (k • b)
  have hi' := h2 i
  have hj' := h1 j
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul,abs_of_pos hk] at hi' hj
  rw [hi] at hi'
  rw [← hj]
  exact le_antisymm (mul_le_mul_of_nonneg_left hj' hk.le) (by rwa [← hj] at hi')

theorem weight_pos_smul {m : ℕ} (hm : 0<m) (k : ℚ) (hk : 0<k)
    (b : Vec m) (hb : b ≠ 0) : weight (k • b) = weight b := by
  have hB := normalMax_pos hm b hb
  ext i
  unfold weight
  rw [normalMax_pos_smul hm k hk]
  simp only [Pi.smul_apply,smul_eq_mul]
  congr 2
  field_simp

/-- The integer numerator before division by Q is bounded by H. -/
theorem weight_numerator_abs {m : ℕ} (hm : 0<m) (b : Vec m) (hb : b ≠ 0) (i : Fin m) :
    |trunc ((H m:ℚ)*b i / normalMax b)| ≤ (H m:ℤ) := by
  have hB := normalMax_pos hm b hb
  have hH := H_pos hm
  have h := trunc_abs_le ((H m:ℚ)*b i/normalMax b)
  rw [abs_div,abs_mul,abs_of_pos hH,abs_of_pos hB] at h
  have hh : (H m:ℚ)*|b i|/normalMax b ≤ H m := by
    apply (div_le_iff₀ hB).mpr
    exact mul_le_mul_of_nonneg_left ((normalMax_spec hm b).1 i) hH.le
  exact_mod_cast h.trans hh

end PCTSP.RationalEllipsoid
