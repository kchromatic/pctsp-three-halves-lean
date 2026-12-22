module

public import PCTSP.Result

@[expose] public section

/-! Arithmetic adapter for the active-ray subroutine. The snapping proof
is adapted from WTAP Uniform/Frontier/RealDecompRay.lean (snapped).
Rows are represented by integer slack and integer directional loss;
the statements here do not depend on tree-path geometry. -/
namespace PCTSP.JoinRayV7

theorem small_probe {s w M : ℤ} (hs : 0 ≤ s) (hM : 0 < M)
    (hw : w ≤ M) (hbad : M*s-w < 0) : s = 0 := by
  by_contra hn
  have h1 : 1 ≤ s := by omega
  have h2 := mul_le_mul_of_nonneg_left h1 hM.le
  linarith

/-- Two adjacent grid probes identify the first blocking row exactly. -/
theorem snapped {k M z w a b : ℤ} (hb : 0 ≤ b) (hbM : b ≤ M) (hwM : w ≤ M)
    (hw : 0 ≤ w) (hl : 0 ≤ M^2 * z - k*w) (hh : M^2 * a - (k+1)*b < 0) :
    0 ≤ b*z - a*w := by
  have hM : 0 ≤ M := hb.trans hbM
  have g : M^2*a + 1 ≤ (k+1)*b := by omega
  by_contra! hn
  have t : b*z+1 ≤ a*w := by omega
  have e : w ≠ 0 := by
    intro he
    rw [he,mul_zero,sub_zero] at hl hn
    by_cases hz : 0 ≤ z
    · exact (not_lt.mpr (mul_nonneg hb hz)) hn
    have hz' : z < 0 := lt_of_not_ge hz
    have hm : 0 < M := by
      by_contra! hn'
      have hmb : b = 0 := by omega
      simp [hmb] at hn
    exact (not_lt.mpr hl) (mul_neg_of_pos_of_neg (sq_pos_of_pos hm) hz')
  have hf : b*w ≤ M^2 := by rw [sq]; exact mul_le_mul hbM hwM hw hM
  have hw' := lt_of_le_of_ne hw (Ne.symm e)
  nlinarith only [mul_nonneg hb hl, mul_le_mul_of_nonneg_right g hw,
    mul_le_mul_of_nonneg_left t (sq_nonneg M),hf,hw']

/-- Negative-loss rows cannot block a forward move; the snapped point
preserves even those rows. This is the general integer row interface. -/
theorem all_rows_after_snap {R : Type} (s w : R → ℤ)
    (a b k M : ℤ) (ha : 0 ≤ a) (hb : 0 < b) (hbM : b ≤ M)
    (hs : ∀ r, 0 ≤ s r) (hw : ∀ r, w r ≤ M)
    (hlo : ∀ r, 0 ≤ M^2*s r-k*w r)
    (hhi : M^2*a-(k+1)*b < 0) :
    ∀ r, 0 ≤ b*s r-a*w r := by
  intro r
  by_cases hr : 0 ≤ w r
  · exact snapped hb.le hbM (hw r) hr (hlo r) hhi
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hr)).trans
      (mul_nonneg hb.le (hs r)))

theorem blocking_row_tight (a b : ℤ) : b*a-a*b = 0 := by ring

theorem preserve_row {s w a b : ℤ} (hs : s = 0) (hw : w = 0) :
    b*s-a*w = 0 := by simp [hs,hw]

/-- Denominator growth along a run of integral-scaled ray updates. -/
theorem denominator_bound (D M : ℕ) (bs : List ℕ)
    (hb : ∀ b ∈ bs, b ≤ M) :
    D * bs.prod ≤ D * M^bs.length := by
  apply Nat.mul_le_mul_left
  induction bs with
  | nil => simp
  | cons b rest ih =>
    simp only [List.prod_cons,List.length_cons,pow_succ]
    calc
      b * rest.prod ≤ M * M^rest.length :=
        Nat.mul_le_mul (hb b (by simp)) (ih (fun a ha => hb a (by simp [ha])))
      _ = M^rest.length * M := Nat.mul_comm _ _

end PCTSP.JoinRayV7
