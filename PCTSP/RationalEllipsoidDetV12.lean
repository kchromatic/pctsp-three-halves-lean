module

public import PCTSP.RationalEllipsoidCoreV12
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Algebra of determinant contraction and a rational cube obstruction. -/
namespace PCTSP.RationalEllipsoid

open Matrix
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem detShape_formula {m : ℕ} (e : ℚ) (w : Vec m) (A : Mat m) :
    (shape e w A).det = (1+16*e^2)^m * (1-e*theta w) * A.det := by
  rw [shape, det_smul, Fintype.card_fin, det_mul]
  have hr : -(e • rankOne w) = Matrix.vecMulVec ((-e) • w) w := by
    rw [Matrix.smul_vecMulVec]
    ext i j
    simp [rankOne]
  rw [sub_eq_add_neg, hr, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hh : dotProduct w ((-e) • w) = -e * theta w := by
    simp only [theta, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hh]
  ring

theorem epsilon_pos {m : ℕ} (hm : 0 < m) : 0 < eps m := by
  have : 0 < (m : ℚ) := by exact_mod_cast hm
  unfold eps
  positivity

theorem epsilon_le {m : ℕ} (hm : 0 < m) : eps m ≤ 1/64 := by
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  unfold eps
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sq_nonneg (m : ℚ)),
    sq_nonneg ((m : ℚ)-1)]

/-- Bernoulli bound without square roots, valid even when the factor is zero. -/
theorem inverse_growth_bound (n : ℕ) {a : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (1+a)^n * (1-(n : ℚ)*a) ≤ 1 := by
  have hB : 1 + (n : ℚ) * (-a) ≤ (1 + (-a))^n :=
    one_add_mul_le_pow (by linarith : (-2 : ℚ) ≤ -a) n
  have hB' : 1 - (n:ℚ)*a ≤ (1-a)^n := by simpa [sub_eq_add_neg] using hB
  have hp : 0 ≤ (1+a)^n := pow_nonneg (by linarith) _
  calc
    _ ≤ (1+a)^n * (1-a)^n := mul_le_mul_of_nonneg_left hB' hp
    _ = ((1+a)*(1-a))^n := (mul_pow ..).symm
    _ ≤ (1:ℚ)^n := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg a]) n
    _ = 1 := one_pow _

theorem shrinkFactor_pos_le {m : ℕ} (hm : 0 < m) {t : ℚ}
    (ht : 1/(m:ℚ)^2 ≤ t) (ht' : t ≤ 1) :
    0 < (1+16*(eps m)^2)^m * (1-eps m*t) ∧
    (1+16*(eps m)^2)^m * (1-eps m*t) ≤ 1 - eps m/(2*(m:ℚ)^2) := by
  let e := eps m
  let x := e/(m:ℚ)^2
  have hm0 : 0 < (m:ℚ) := by exact_mod_cast hm
  have hm1 : (1:ℚ) ≤ m := by exact_mod_cast hm
  have he : 0 < e := epsilon_pos hm
  have he' : e ≤ 1/64 := epsilon_le hm
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x ≤ 1/64 := by
    dsimp [x]
    apply (div_le_iff₀ (by positivity : 0 < (m:ℚ)^2)).2
    nlinarith [sq_nonneg ((m:ℚ)-1)]
  have heq : (m:ℚ)*(16*e^2) = x/4 := by
    dsimp [x, e, eps]
    field_simp [ne_of_gt hm0] <;> ring
  have ha : 0 ≤ 16*e^2 := by positivity
  have ha' : 16*e^2 ≤ 1 := by
    nlinarith [mul_nonneg (le_of_lt he) (sub_nonneg.mpr he')]
  have hB := inverse_growth_bound m ha ha'
  rw [heq] at hB
  have hB' : (1+16*e^2)^m ≤ 1/(1-x/4) :=
    (le_div_iff₀ (by linarith)).2 hB
  have hsmall : 1-e*t ≤ 1-x := by
    dsimp [x]
    have := mul_le_mul_of_nonneg_left ht (le_of_lt he)
    rw [mul_one_div] at this
    linarith
  have hnonneg : 0 < 1-e*t := by
    have := mul_le_mul_of_nonneg_left ht' (le_of_lt he)
    linarith
  have hineq : (1-x)/(1-x/4) ≤ 1-x/2 := by
    apply (div_le_iff₀ (by linarith)).2
    nlinarith [sq_nonneg x]
  constructor
  · exact mul_pos (pow_pos (by linarith) _) hnonneg
  · change (1+16*e^2)^m*(1-e*t) ≤ 1-e/(2*(m:ℚ)^2)
    calc
      _ ≤ (1/(1-x/4))*(1-x) :=
        mul_le_mul hB' hsmall (le_of_lt hnonneg) (div_nonneg (by norm_num) (by linarith))
      _ = (1-x)/(1-x/4) := by ring
      _ ≤ 1-x/2 := hineq
      _ = 1-e/(2*(m:ℚ)^2) := by dsimp [x]; ring

theorem detShape_contraction {m : ℕ} (hm : 0 < m) (w : Vec m) (A : Mat m)
    (ht : 1/(m:ℚ)^2 ≤ theta w) (ht' : theta w ≤ 1) (hA : 0 < A.det) :
    0 < (shape (eps m) w A).det ∧
    (shape (eps m) w A).det ≤ (1-eps m/(2*(m:ℚ)^2))*A.det := by
  rw [detShape_formula]
  have h := shrinkFactor_pos_le hm ht ht'
  exact ⟨mul_pos h.1 hA, mul_le_mul_of_nonneg_right h.2 hA.le⟩

/-- After L contraction factors with L≥1, the determinant has at least halved. -/
theorem halving_pow {L : ℕ} (hL : 0 < L) :
    (1-1/(L:ℚ))^L ≤ 1/2 := by
  have hL0 : 0 < (L : ℚ) := by exact_mod_cast hL
  have hL1 : (1 : ℚ) ≤ L := by exact_mod_cast hL
  have h1 : 0 ≤ 1/(L:ℚ) := by positivity
  have h2 : 1/(L:ℚ) ≤ 1 := by simpa using
    (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) hL1)
  have hB : 1 + (L:ℚ)*(1/(L:ℚ)) ≤ (1+1/(L:ℚ))^L :=
    one_add_mul_le_pow (by linarith : (-2:ℚ) ≤ 1/(L:ℚ)) L
  have heq : (L:ℚ)*(1/(L:ℚ)) = 1 := by field_simp
  rw [heq] at hB
  have hp : 0 ≤ (1-1/(L:ℚ))^L := pow_nonneg (by linarith) _
  have hP : (1+1/(L:ℚ))^L*(1-1/(L:ℚ))^L ≤ 1 := by
    rw [← mul_pow]
    simpa using (pow_le_pow_left₀
      (mul_nonneg (by linarith : (0:ℚ) ≤ 1+1/(L:ℚ)) (by linarith : (0:ℚ) ≤ 1-1/(L:ℚ)))
      (by nlinarith [sq_nonneg (1/(L:ℚ))] : (1+1/(L:ℚ))*(1-1/(L:ℚ)) ≤ 1) L)
  have hM := mul_le_mul_of_nonneg_right hB hp
  linarith


/-- Leibniz upper bound on the absolute determinant of a matrix with bounded entries. -/
theorem det_abs_entry_bound {m : ℕ} (B : Mat m) {b : ℚ} (_hb : 0 ≤ b)
    (hB : ∀ i j, |B i j| ≤ b) :
    |B.det| ≤ (m.factorial:ℚ)*b^m := by
  classical
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), b^m := by
      apply Finset.sum_le_sum
      intro σ hσ
      have hsign : |((Equiv.Perm.sign σ : ℤ):ℚ)| = 1 := by exact_mod_cast Equiv.Perm.sign_abs σ
      rw [abs_mul, hsign, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin m, b := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hB (σ i) i)
        _ = b^m := by simp
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

theorem ball_abs_coordinate {m : ℕ} {y : Vec m} (hy : ball y) (i : Fin m) :
    |y i| ≤ 1 := by
  apply abs_le_of_sq_le_sq _ (by norm_num)
  rw [show (1:ℚ)^2 = 1 by norm_num]
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Fin m => y j * y j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  unfold ball theta dotProduct at hy
  rw [pow_two]
  exact h.trans hy

/-- It suffices that the two opposite endpoints of every coordinate segment
    survive in the ellipsoid. Construct a right inverse from their preimages;
    this avoids requiring determinant or inverse computation by the loop. -/
theorem cube_endpoints_det_lower {m : ℕ} (c z : Vec m) (A : Mat m)
    {rho : ℚ} (hrho : 0 < rho)
    (hplus : ∀ j : Fin m, ellipsoid c A (z + Pi.single j rho))
    (hminus : ∀ j : Fin m, ellipsoid c A (z - Pi.single j rho)) :
    rho^m / (m.factorial:ℚ) ≤ |A.det| := by
  classical
  choose yp hp hxp using hplus
  choose ym hm hxm using hminus
  let B : Mat m := fun i j => ((yp j i) - (ym j i))/(2*rho)
  have hAB : A * B = 1 := by
    ext i j
    have hh : A *ᵥ (yp j - ym j) = (2:ℚ) • Pi.single j rho := by
      rw [Matrix.mulVec_sub]
      ext k
      have h1 := congrFun (hxp j) k
      have h2 := congrFun (hxm j) k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      linarith
    have hscaled : A *ᵥ ((1/(2*rho)) • (yp j - ym j)) = Pi.single j (1:ℚ) := by
      rw [Matrix.mulVec_smul, hh]
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs
      · field_simp
      · ring
    have hab := congrFun hscaled i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hab
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [show (if i = j then (1:ℚ) else 0) = (Pi.single j (1:ℚ) : Vec m) i by simp [Pi.single_apply]]
    convert hab using 1
    apply Finset.sum_congr rfl
    intro k hk
    simp only [B]
    ring
  have hB (i j : Fin m) : |B i j| ≤ 1/rho := by
    change |(yp j i - ym j i)/(2*rho)| ≤ 1/rho
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*rho)]
    apply (div_le_iff₀ (by positivity : (0:ℚ) < 2*rho)).2
    have hy1 := ball_abs_coordinate (hp j) i
    have hy2 := ball_abs_coordinate (hm j) i
    have hy3 := abs_sub (yp j i) (ym j i)
    rw [show (1/rho)*(2*rho) = 2 by field_simp]
    linarith
  have hdet := det_abs_entry_bound B (by positivity : (0:ℚ) ≤ 1/rho) hB
  have hprod : |A.det| * |B.det| = 1 := by
    have h := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one] at h
    rw [← abs_mul, h, abs_one]
  have hfac : 0 < (m.factorial:ℚ) := by exact_mod_cast Nat.factorial_pos m
  have hpow : 0 < rho^m := by positivity
  have hM := mul_le_mul_of_nonneg_left hdet (abs_nonneg A.det)
  rw [hprod] at hM
  apply (div_le_iff₀ hfac).2
  rw [div_pow, one_pow, mul_one_div, ← mul_div_assoc] at hM
  have := (le_div_iff₀ hpow).1 hM
  nlinarith

/-- A retained cube of radius rho implies the rational determinant lower bound. -/
theorem cube_det_lower {m : ℕ} (c z : Vec m) (A : Mat m)
    {rho : ℚ} (hrho : 0 < rho)
    (hcube : ∀ x : Vec m, (∀ i, |x i-z i| ≤ rho) → ellipsoid c A x) :
    rho^m / (m.factorial:ℚ) ≤ |A.det| := by
  apply cube_endpoints_det_lower c z A hrho
  · intro j
    apply hcube
    intro i
    simp only [Pi.add_apply, add_sub_cancel_left, Pi.single_apply]
    split_ifs <;> simp [abs_of_pos hrho, hrho.le]
  · intro j
    apply hcube
    intro i
    simp only [Pi.sub_apply, sub_sub_cancel_left, Pi.single_apply, abs_neg]
    split_ifs <;> simp [abs_of_pos hrho, hrho.le]


/-- Number of unsuccessful iterations per factor-two shrinkage. -/
def shrinkBlock (m : ℕ) : ℕ := 2*m^2*H m

/-- Binary length of the explicit determinant ratio in the manuscript. -/
def shrinkBlocks (m U : ℕ) : ℕ := Nat.size ((2*m)^m * m.factorial * (4*(1+U))^m)
def stopCount (m U : ℕ) : ℕ := shrinkBlock m * shrinkBlocks m U
def cubeRadius (U : ℕ) : ℚ := 1/(4*(1+(U:ℚ)))

theorem shrinkBlock_pos {m : ℕ} (hm : 0 < m) : 0 < shrinkBlock m := by
  unfold shrinkBlock H
  positivity

theorem shrinkFactor_eq {m : ℕ} (hm : 0 < m) :
    1-eps m/(2*(m:ℚ)^2) = 1-1/(shrinkBlock m:ℚ) := by
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  simp only [shrinkBlock, H, eps, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [ne_of_gt hm']

/-- Product induction over exactly k failed tests, giving positivity and contraction. -/
theorem failed_shapes_det_bound {m : ℕ} (hm : 0 < m)
    (A : ℕ → Mat m) (w : ℕ → Vec m) (hA0 : 0 < (A 0).det)
    {k : ℕ}
    (hstep : ∀ i < k, A (i+1) = shape (eps m) (w i) (A i))
    (hw : ∀ i < k, 1/(m:ℚ)^2 ≤ theta (w i) ∧ theta (w i) ≤ 1) :
    0 < (A k).det ∧
    (A k).det ≤ (1-1/(shrinkBlock m:ℚ))^k * (A 0).det := by
  have hL1 : (1:ℚ) ≤ shrinkBlock m := by exact_mod_cast shrinkBlock_pos hm
  have hq : 0 ≤ 1-1/(shrinkBlock m:ℚ) := by
    apply sub_nonneg.mpr
    simpa only [one_div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) hL1
  induction k with
  | zero => exact ⟨hA0, by simp⟩
  | succ k ih =>
    have hp := ih (fun i hi => hstep i (by omega)) (fun i hi => hw i (by omega))
    have ht := hw k (by omega)
    rw [hstep k (by omega)]
    have hd := detShape_contraction hm (w k) (A k) ht.1 ht.2 hp.1
    rw [shrinkFactor_eq hm] at hd
    refine ⟨hd.1, hd.2.trans ?_⟩
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left hp.2 hq
    simpa only [mul_assoc, mul_comm, mul_left_comm] using this

/-- Initial determinant is an explicit power; after stopCount consecutive
    failures the determinant is strictly below the retained-cube minimum. -/
theorem stopped_det_lt {m U : ℕ} (hm : 0 < m) (A : ℕ → Mat m) (w : ℕ → Vec m)
    (hA0 : A 0 = (2*(m:ℚ)) • (1 : Mat m))
    (hstep : ∀ i < stopCount m U, A (i+1) = shape (eps m) (w i) (A i))
    (hw : ∀ i < stopCount m U, 1/(m:ℚ)^2 ≤ theta (w i) ∧ theta (w i) ≤ 1) :
    0 < (A (stopCount m U)).det ∧
    (A (stopCount m U)).det < (cubeRadius U)^m/(m.factorial:ℚ) := by
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have hdet0 : (A 0).det = (2*(m:ℚ))^m := by rw [hA0, det_smul, Fintype.card_fin, det_one, mul_one]
  have hdet0pos : 0 < (A 0).det := by rw [hdet0]; positivity
  have hb := failed_shapes_det_bound hm A w hdet0pos hstep hw
  refine ⟨hb.1, hb.2.trans_lt ?_⟩
  rw [stopCount, pow_mul, hdet0]
  have hL1 : (1:ℚ) ≤ shrinkBlock m := by exact_mod_cast shrinkBlock_pos hm
  have hq : 0 ≤ 1-1/(shrinkBlock m:ℚ) := by
    apply sub_nonneg.mpr
    simpa only [one_div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) hL1
  have hh := pow_le_pow_left₀ (pow_nonneg hq _) (halving_pow (shrinkBlock_pos hm)) (shrinkBlocks m U)
  apply (mul_le_mul_of_nonneg_right hh (pow_nonneg (by positivity) _)).trans_lt
  let d : ℚ := 4*(1+(U:ℚ))
  have hd : 0 < d := by dsimp [d]; positivity
  have hf : 0 < (m.factorial:ℚ) := by exact_mod_cast Nat.factorial_pos m
  have hnat := Nat.lt_size_self ((2*m)^m * m.factorial * (4*(1+U))^m)
  have hc : (2*(m:ℚ))^m * (m.factorial:ℚ) * d^m < 2^(shrinkBlocks m U) := by
    dsimp only [d, shrinkBlocks]
    exact_mod_cast hnat
  change (1/2:ℚ)^(shrinkBlocks m U) * (2*(m:ℚ))^m <
    (1/d)^m/(m.factorial:ℚ)
  rw [div_pow, one_pow, div_pow, one_pow]
  apply (lt_div_iff₀ hf).2
  calc
    _ = ((2*(m:ℚ))^m*(m.factorial:ℚ))/2^(shrinkBlocks m U) := by ring
    _ < 1/d^m := by
      apply (div_lt_div_iff₀ (pow_pos (by norm_num : (0:ℚ)<2) _) (pow_pos hd _)).2
      simpa only [one_mul] using hc

/-- At the explicit stopping count, there cannot be a surviving cube.
    No inverse or real-valued volume measure is part of this theorem. -/
theorem stopped_no_cube {m U : ℕ} (hm : 0 < m) (A : ℕ → Mat m) (w : ℕ → Vec m)
    (hA0 : A 0 = (2*(m:ℚ)) • (1 : Mat m))
    (hstep : ∀ i < stopCount m U, A (i+1) = shape (eps m) (w i) (A i))
    (hw : ∀ i < stopCount m U, 1/(m:ℚ)^2 ≤ theta (w i) ∧ theta (w i) ≤ 1)
    (c z : Vec m) :
    ¬ (∀ x : Vec m, (∀ i, |x i-z i| ≤ cubeRadius U) →
      ellipsoid c (A (stopCount m U)) x) := by
  intro hc
  have hr : 0 < cubeRadius U := by unfold cubeRadius; positivity
  have h := stopped_det_lt hm A w hA0 hstep hw
  have hl := cube_det_lower c z (A (stopCount m U)) hr hc
  rw [abs_of_pos h.1] at hl
  exact (not_lt_of_ge hl) h.2

end PCTSP.RationalEllipsoid
