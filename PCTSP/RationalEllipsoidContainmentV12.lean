module

public import PCTSP.RationalEllipsoidCoreV12

@[expose] public section

namespace PCTSP.RationalEllipsoid
open Matrix
open scoped BigOperators

/-- The arithmetic inequality in the containment argument. -/
theorem containmentScalar (e t th ξ : ℚ)
    (he : 0 < e) (he' : e ≤ 1/64)
    (ht₁ : -1 ≤ t) (ht₂ : t ≤ e)
    (hth₁ : 0 ≤ th) (hth₂ : th ≤ 1)
    (hξ₁ : 0 ≤ ξ) (hξ₂ : ξ ≤ 2*e) :
    1+8*e*t+16*e^2*th+(2*ξ+ξ^2*th)*(t+4*e*th)^2 ≤ (1+16*e^2)^2 := by
  have h16 : 16*e^2*th ≤ 16*e^2 := by nlinarith [mul_nonneg (sq_nonneg e) (sub_nonneg.mpr hth₂)]
  have he2 : e^2 ≤ e/64 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he')]
  have hξsq : ξ^2 ≤ (2*e)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hξ₂) (show 0 ≤ 2*e+ξ by linarith)]
  have hξsqth : ξ^2*th ≤ ξ^2 := by nlinarith [mul_nonneg (sq_nonneg ξ) (sub_nonneg.mpr hth₂)]
  have h5 : 2*ξ+ξ^2*th ≤ 5*e := by nlinarith
  have hthsq : th^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hth₂) (show 0 ≤ 1+th by linarith)]
  have htht : th*t ≤ e := calc
    th*t ≤ th*e := mul_le_mul_of_nonneg_left ht₂ hth₁
    _ ≤ 1*e := mul_le_mul_of_nonneg_right hth₂ he.le
    _ = e := one_mul e
  have h24 : (t+4*e*th)^2 ≤ t^2+24*e^2 := by
    nlinarith [mul_le_mul_of_nonneg_left htht he.le,
      mul_le_mul_of_nonneg_left hthsq (sq_nonneg e)]
  have h13 : 8*t+5*t^2 ≤ 13*e := by
    by_cases ht : 0 ≤ t
    · have htt : t ≤ 1 := by linarith
      nlinarith [mul_nonneg ht (sub_nonneg.mpr htt)]
    · have htn : t ≤ 0 := le_of_not_ge ht
      nlinarith [mul_nonneg (show 0 ≤ -t by linarith) (show 0 ≤ 1+t by linarith)]
  calc
    _ ≤ 1+8*e*t+16*e^2+5*e*(t+4*e*th)^2 := by
      linarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg (t+4*e*th))]
    _ ≤ 1+8*e*t+16*e^2+5*e*(t^2+24*e^2) := by
      linarith [mul_le_mul_of_nonneg_left h24 (show 0 ≤ 5*e by positivity)]
    _ ≤ 1+(16+13+120*e)*e^2 := by
      nlinarith [mul_le_mul_of_nonneg_left h13 he.le]
    _ ≤ (1+16*e^2)^2 := by
      have h120 : 120*e ≤ 3 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h120 (sq_nonneg e), sq_nonneg (e^2)]

theorem theta_nonneg {m : ℕ} (w : Vec m) : 0 ≤ theta w := by
  unfold theta dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

theorem theta_add_smul {m : ℕ} (y w : Vec m) (t : ℚ) :
    theta (y+t • w) = theta y+2*t*dotProduct w y+t^2*theta w := by
  simp only [theta, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm y w]
  ring

theorem theta_smul {m : ℕ} (y : Vec m) (r : ℚ) : theta (r • y) = r^2*theta y := by
  simp only [theta, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem rankOne_mulVec {m : ℕ} (w z : Vec m) :
    rankOne w *ᵥ z = dotProduct w z • w := by
  ext i
  simp only [rankOne, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

def xi (e th : ℚ) : ℚ := e/(1-e*th)

theorem xi_bounds {e th : ℚ} (he : 0 < e) (he' : e ≤ 1/64)
    (_hth₁ : 0 ≤ th) (hth₂ : th ≤ 1) :
    0 < 1-e*th ∧ 0 ≤ xi e th ∧ xi e th ≤ 2*e := by
  have hh : e*th ≤ e := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hth₂)]
  have hp : 0 < 1-e*th := by linarith
  refine ⟨hp, div_nonneg he.le hp.le, ?_⟩
  apply (div_le_iff₀ hp).mpr
  have : 0 ≤ 2*(1-e*th)-1 := by linarith
  nlinarith [mul_nonneg he.le this]

/-- Explicit action of the rank-one inverse, verified without assuming invertibility. -/
theorem inverseAction {m : ℕ} (e : ℚ) (w u : Vec m)
    (hne : 1-e*theta w ≠ 0) :
    (1-e • rankOne w) *ᵥ (u+(xi e (theta w)*dotProduct w u) • w) = u := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, rankOne_mulVec, dotProduct_add, dotProduct_smul]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change u i + xi e (theta w) * dotProduct w u * w i -
    e * ((dotProduct w u + xi e (theta w) * dotProduct w u * theta w) * w i) = u i
  unfold xi
  field_simp
  ring

/-- The update contains every old point on the retained side, given the normalized cut direction. -/
theorem containsNormalized {m : ℕ} (e : ℚ) (w c : Vec m) (A : Mat m) (y : Vec m)
    (he : 0 < e) (he' : e ≤ 1/64) (hw : theta w ≤ 1) (hy : ball y)
    (ht₁ : -1 ≤ dotProduct w y) (ht₂ : dotProduct w y ≤ e) :
    ellipsoid (center e w c A) (shape e w A) (c+A*ᵥy) := by
  let th := theta w
  let t := dotProduct w y
  let u := y+(4*e) • w
  let v := u+(xi e th*dotProduct w u) • w
  let r := 1+16*e^2
  have hr : r ≠ 0 := by dsimp [r]; positivity
  have hth := theta_nonneg w
  obtain ⟨hp, hξ₁, hξ₂⟩ := xi_bounds he he' hth hw
  have hdot : dotProduct w u = t+4*e*th := by
    simp [u, dotProduct_add, dotProduct_smul, smul_eq_mul, t, th, theta]
  have hv : theta v ≤ r^2 := by
    have hh : theta v = theta y+8*e*t+16*e^2*th+(2*xi e th+(xi e th)^2*th)*(t+4*e*th)^2 := by
      dsimp only [v]
      rw [theta_add_smul, hdot]
      -- theta u has its own expansion.
      have hu : theta u = theta y+2*(4*e)*t+(4*e)^2*th := theta_add_smul y w (4*e)
      rw [hu]
      ring
    rw [hh]
    have hy' : theta y ≤ 1 := hy
    exact le_trans (by linarith) (containmentScalar e t th (xi e th) he he' ht₁ ht₂ hth hw hξ₁ hξ₂)
  refine ⟨r⁻¹ • v, ?_, ?_⟩
  · unfold ball
    rw [theta_smul]
    calc
      _ ≤ (r⁻¹)^2*r^2 := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = 1 := by field_simp
  · have hinv : (1-e • rankOne w) *ᵥ v = u := inverseAction e w u (ne_of_gt hp)
    unfold shape center
    change c + A *ᵥ y = c - (4*e) • (A *ᵥ w) + (r • (A * (1-e • rankOne w))) *ᵥ (r⁻¹ • v)
    rw [smul_mulVec, mulVec_smul, ← mul_smul, mul_inv_cancel₀ hr, one_smul,
      ← mulVec_mulVec, hinv]
    dsimp only [u]
    rw [mulVec_add, mulVec_smul]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

end PCTSP.RationalEllipsoid
