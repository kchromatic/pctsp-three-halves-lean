module

public import PCTSP.RationalEllipsoidContainmentV12
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace PCTSP.RationalEllipsoid
open Matrix
open scoped BigOperators

/-- Integer truncation towards zero, as specified by the machine appendix. -/
def trunc (x : ℚ) : ℤ := if 0 ≤ x then ⌊x⌋ else -⌊-x⌋

theorem trunc_abs_le (x : ℚ) : |(trunc x : ℚ)| ≤ |x| := by
  unfold trunc
  split_ifs with hx
  · have hh : 0 ≤ (⌊x⌋ : ℚ) := by exact_mod_cast Int.floor_nonneg.mpr hx
    rw [abs_of_nonneg hh, abs_of_nonneg hx]
    exact Int.floor_le x
  · have hx' : 0 ≤ -x := by linarith
    have hh : 0 ≤ (⌊-x⌋ : ℚ) := by exact_mod_cast Int.floor_nonneg.mpr hx'
    rw [Int.cast_neg, abs_neg, abs_of_nonneg hh, abs_of_nonpos (by linarith : x ≤ 0)]
    exact Int.floor_le (-x)

theorem trunc_error (x : ℚ) : |(trunc x : ℚ)-x| ≤ 1 := by
  unfold trunc
  split_ifs with hx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]
  · rw [Int.cast_neg, abs_of_nonneg (by linarith [Int.floor_le (-x)])]
    linarith [Int.lt_floor_add_one (-x)]

theorem trunc_intCast (k : ℤ) : trunc (k : ℚ) = k := by
  unfold trunc
  split_ifs with hk
  · simp
  · rw [← Int.cast_neg, Int.floor_intCast, neg_neg]

def normalMax {m : ℕ} (b : Vec m) : ℚ :=
  if hm : 0 < m then (Finset.univ.image (fun i => |b i|)).max'
    (Finset.Nonempty.image ⟨⟨0,hm⟩,Finset.mem_univ _⟩ _)
  else 0

theorem normalMax_spec {m : ℕ} (hm : 0 < m) (b : Vec m) :
    (∀ i, |b i| ≤ normalMax b) ∧ ∃ i, |b i| = normalMax b := by
  unfold normalMax
  rw [dite_eq_left hm]
  constructor
  · intro i
    apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image (fun i : Fin m => |b i|)) _)
    exact ⟨i,hi⟩

theorem normalMax_pos {m : ℕ} (hm : 0 < m) (b : Vec m) (hb : b ≠ 0) :
    0 < normalMax b := by
  by_contra! h
  apply hb
  ext i
  have h' := (normalMax_spec hm b).1 i
  exact abs_eq_zero.mp (le_antisymm (h'.trans h) (abs_nonneg _))

/-- Normalized integer numerators divided by the explicit common denominator Q. -/
def weight {m : ℕ} (b : Vec m) : Vec m :=
  fun i => (trunc ((H m : ℚ)*b i / normalMax b) : ℚ)/(Q m : ℚ)

theorem cast_H (m : ℕ) : (H m : ℚ) = 64*(m:ℚ)^3 := by simp [H]
theorem cast_Q (m : ℕ) : (Q m : ℚ) = (m:ℚ)*(H m:ℚ) := by simp [Q]
theorem eps_eq_inv_H (m : ℕ) : eps m = 1/(H m:ℚ) := by rw [cast_H, eps]
theorem H_pos {m : ℕ} (hm : 0 < m) : 0 < (H m:ℚ) := by rw [cast_H]; positivity
theorem Q_pos {m : ℕ} (hm : 0 < m) : 0 < (Q m:ℚ) := by rw [cast_Q]; exact mul_pos (by positivity) (H_pos hm)

theorem eps_bounds {m : ℕ} (hm : 0 < m) : 0 < eps m ∧ eps m ≤ 1/64 := by
  rw [eps_eq_inv_H,cast_H]
  have h1 : (1:ℚ) ≤ m := by exact_mod_cast hm
  have h3 : (1:ℚ) ≤ (m:ℚ)^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (m:ℚ)), mul_nonneg (sub_nonneg.mpr h1) (show (0:ℚ) ≤ m by positivity)]
  constructor
  · positivity
  · apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ)<64)).mpr
    linarith

theorem weight_abs_le {m : ℕ} (hm : 0 < m) (b : Vec m) (hb : b ≠ 0) (i : Fin m) :
    |weight b i| ≤ 1/(m:ℚ) := by
  have hB := normalMax_pos hm b hb
  have hH := H_pos hm
  have hQ := Q_pos hm
  have hm' : (0:ℚ) < m := by positivity
  unfold weight
  rw [abs_div, abs_of_pos hQ]
  apply (div_le_iff₀ hQ).mpr
  have h := trunc_abs_le ((H m : ℚ)*b i/normalMax b)
  rw [abs_div,abs_mul,abs_of_pos hH,abs_of_pos hB] at h
  have hh : (H m : ℚ)*|b i|/normalMax b ≤ H m := by
    apply (div_le_iff₀ hB).mpr
    exact mul_le_mul_of_nonneg_left ((normalMax_spec hm b).1 i) hH.le
  have hq : (1/(m:ℚ))*(Q m:ℚ) = H m := by rw [cast_Q]; field_simp
  simpa only [hq] using h.trans hh

theorem weight_error {m : ℕ} (hm : 0 < m) (b : Vec m) (hb : b ≠ 0) (i : Fin m) :
    |weight b i - b i/((m:ℚ)*normalMax b)| ≤ 1/(Q m:ℚ) := by
  have hB := normalMax_pos hm b hb
  have hH := H_pos hm
  have hQ := Q_pos hm
  have hm' : (0:ℚ) < m := by positivity
  have heq : b i/((m:ℚ)*normalMax b) = ((H m:ℚ)*b i/normalMax b)/(Q m:ℚ) := by
    rw [cast_Q]; field_simp
  unfold weight
  rw [heq, ← sub_div, abs_div, abs_of_pos hQ]
  exact div_le_div_of_nonneg_right (trunc_error _) hQ.le

theorem weight_max_eq {m : ℕ} (hm : 0 < m) (b : Vec m) (hb : b ≠ 0) :
    ∃ i, |weight b i| = 1/(m:ℚ) := by
  have hB := normalMax_pos hm b hb
  have hQ := Q_pos hm
  have hH := H_pos hm
  have hm' : (0:ℚ)<m := by positivity
  obtain ⟨i,hi⟩ := (normalMax_spec hm b).2
  refine ⟨i,?_⟩
  have hab : |(H m:ℚ)*b i/normalMax b| = H m := by
    rw [abs_div, abs_mul, abs_of_pos hH, abs_of_pos hB,hi]; field_simp
  rcases abs_cases ((H m:ℚ)*b i/normalMax b) with ⟨hs,_⟩ | ⟨hs,_⟩
  · have hh : (H m:ℚ)*b i/normalMax b = (H m:ℚ) := hs.symm.trans hab
    unfold weight
    rw [hh, ← Int.cast_natCast, trunc_intCast, Int.cast_natCast, abs_div, abs_of_pos hH, abs_of_pos hQ,cast_Q]
    field_simp
  · have hh : (H m:ℚ)*b i/normalMax b = -(H m:ℚ) := by linarith
    unfold weight
    rw [hh, ← Int.cast_natCast, ← Int.cast_neg, trunc_intCast, Int.cast_neg, Int.cast_natCast,abs_div, abs_neg,abs_of_pos hH,abs_of_pos hQ,cast_Q]
    field_simp

theorem weight_l1 {m : ℕ} (hm : 0 < m) (b : Vec m) (hb : b ≠ 0) :
    ∑ i, |weight b i| ≤ 1 := by
  have h : (0:ℚ) < m := by positivity
  calc
    _ ≤ ∑ _i : Fin m, 1/(m:ℚ) := Finset.sum_le_sum (fun i _ => weight_abs_le hm b hb i)
    _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, h.ne']

theorem theta_coord_le {m : ℕ} (y : Vec m) (i : Fin m) : y i^2 ≤ theta y := by
  unfold theta dotProduct
  rw [pow_two]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)

theorem ball_abs_coord {m : ℕ} (y : Vec m) (hy : ball y) (i : Fin m) : |y i| ≤ 1 := by
  have hy' : y i^2 ≤ 1 := (theta_coord_le y i).trans hy
  rw [abs_le]
  constructor <;> nlinarith

theorem weight_theta {m : ℕ} (hm : 0 < m) (b : Vec m) (hb : b ≠ 0) :
    1/(m:ℚ)^2 ≤ theta (weight b) ∧ theta (weight b) ≤ 1 := by
  have h1 : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hmi : (0:ℚ) < m := by positivity
  have h1m : 1/(m:ℚ) ≤ 1 := by apply (div_le_iff₀ hmi).mpr; simpa using h1
  constructor
  · obtain ⟨i,hi⟩ := weight_max_eq hm b hb
    calc
      _ = |weight b i|^2 := by rw [hi]; ring
      _ = weight b i^2 := sq_abs _
      _ ≤ _ := theta_coord_le (weight b) i
  · calc
      theta (weight b) ≤ ∑ i, |weight b i| := by
        unfold theta dotProduct
        apply Finset.sum_le_sum
        intro i _
        have h := (weight_abs_le hm b hb i).trans h1m
        have hs : |weight b i|^2 = weight b i^2 := sq_abs _
        nlinarith [mul_nonneg (abs_nonneg (weight b i)) (sub_nonneg.mpr h)]
      _ ≤ 1 := weight_l1 hm b hb

theorem weight_dot_bounds {m : ℕ} (hm : 0<m) (b y : Vec m) (hb : b ≠ 0)
    (hy : ball y) (hcut : dotProduct b y ≤ 0) :
    -1 ≤ dotProduct (weight b) y ∧ dotProduct (weight b) y ≤ eps m := by
  have hmi : (0:ℚ) < m := by positivity
  have hB := normalMax_pos hm b hb
  have hQ := Q_pos hm
  have hyi := ball_abs_coord y hy
  have hlow : |dotProduct (weight b) y| ≤ 1 := by
    calc
      _ ≤ ∑ i, |weight b i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |weight b i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_left (hyi i) (abs_nonneg (weight b i))
      _ ≤ 1 := weight_l1 hm b hb
  refine ⟨(abs_le.mp hlow).1, ?_⟩
  let r : ℚ := ((m:ℚ)*normalMax b)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let d : Vec m := weight b - r • b
  have hd : ∀ i, |d i| ≤ 1/(Q m:ℚ) := by
    intro i
    dsimp [d,r]
    simpa only [div_eq_mul_inv, mul_comm (b i) _] using weight_error hm b hb i
  have he : |dotProduct d y| ≤ eps m := calc
    _ ≤ ∑ i, |d i*y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, 1/(Q m:ℚ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      calc
        _ ≤ |d i| * 1 := mul_le_mul_of_nonneg_left (hyi i) (abs_nonneg _)
        _ ≤ _ := by simpa using hd i
    _ = eps m := by
      simp [Finset.sum_const,nsmul_eq_mul,cast_Q,eps_eq_inv_H]
      field_simp
  have hd_eq : dotProduct d y = dotProduct (weight b) y - r*dotProduct b y := by
    simp only [d,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  have hn : r*dotProduct b y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le hcut
  linarith [(abs_le.mp he).2]

/-- Fully instantiated rational-cut containment, with the exact truncation and update formulas. -/
theorem cutContainment {m : ℕ} (hm : 0<m) (A : Mat m) (c h x : Vec m)
    (hb : Aᵀ *ᵥ h ≠ 0) (hx : ellipsoid c A x) (hcut : dotProduct h (x-c) ≤ 0) :
    ellipsoid (center (eps m) (weight (Aᵀ *ᵥ h)) c A)
      (shape (eps m) (weight (Aᵀ *ᵥ h)) A) x := by
  rcases hx with ⟨y,hy,rfl⟩
  have hcut' : dotProduct (Aᵀ *ᵥ h) y ≤ 0 := by
    rw [dotProduct_comm, dotProduct_transpose_mulVec]
    have heq : c + A *ᵥ y - c = A *ᵥ y := by ext i; simp [Pi.add_apply,Pi.sub_apply]
    simpa only [heq] using hcut
  obtain ⟨he, he'⟩ := eps_bounds hm
  obtain ⟨ht₁, ht₂⟩ := weight_dot_bounds hm (Aᵀ *ᵥ h) y hb hy hcut'
  exact containsNormalized (eps m) (weight (Aᵀ *ᵥ h)) c A y he he'
    (weight_theta hm _ hb).2 hy ht₁ ht₂

end PCTSP.RationalEllipsoid
