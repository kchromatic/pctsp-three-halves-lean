module

public import PCTSP.RealDiscountedV6

@[expose] public section

/-! The projected-ascent update and the exact rational phase estimate in
Appendix C. All coordinates, including the step size, are rational. -/
namespace PCTSP.ProjectedGradientV12
open Finset
variable {ι : Type} [Fintype ι]

def box (cap q : ι → ℚ) : Prop := ∀ i, 0 ≤ q i ∧ q i ≤ cap i

def clip (a x : ℚ) : ℚ := min a (max 0 x)

def update (cap : ι → ℚ) (η : ℚ) (q g : ι → ℚ) : ι → ℚ :=
  fun i => clip (cap i) (q i + η * g i)

def dot (p q : ι → ℚ) : ℚ := ∑ i, p i * q i

def distSq (p q : ι → ℚ) : ℚ := ∑ i, (p i - q i)^2

lemma clip_box {a x : ℚ} (ha : 0 ≤ a) : 0 ≤ clip a x ∧ clip a x ≤ a :=
  ⟨le_min ha (le_max_left 0 x),min_le_left _ _⟩

lemma update_box {cap : ι → ℚ} (hcap : ∀ i, 0 ≤ cap i) (η : ℚ) (q g : ι → ℚ) :
    box cap (update cap η q g) := fun i => clip_box (hcap i)

lemma clip_dist {a x y : ℚ} (hy : 0 ≤ y ∧ y ≤ a) :
    (clip a x - y)^2 ≤ (x-y)^2 := by
  unfold clip
  by_cases hx : x < 0
  · rw [max_eq_left hx.le,min_eq_right (hy.1.trans hy.2)]
    nlinarith [mul_nonneg (show 0 ≤ -x by linarith) hy.1, sq_nonneg x]
  · have hx0 : 0 ≤ x := le_of_not_gt hx
    rw [max_eq_right hx0]
    by_cases hxa : x ≤ a
    · simp [min_eq_right hxa]
    · rw [min_eq_left (le_of_not_ge hxa)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hxa))
        (sub_nonneg.mpr hy.2),sq_nonneg (x-a)]

/-- Nonexpansiveness of clipping and the squared-distance identity,
in the exact form used in the phase telescoping proof. -/
theorem step_bound {cap q z g : ι → ℚ} {η M : ℚ}
    (hz : box cap z) (hg : dot g g ≤ M) :
    2 * η * dot g (fun i => z i - q i) ≤
      distSq q z - distSq (update cap η q g) z + η^2*M := by
  have hh : distSq (update cap η q g) z ≤
      ∑ i, (q i + η*g i - z i)^2 := by
    exact sum_le_sum (fun i _ => clip_dist (hz i))
  have he : (∑ i, (q i + η*g i - z i)^2) =
      distSq q z - 2*η*dot g (fun i => z i - q i) + η^2*dot g g := by
    unfold distSq dot
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he] at hh
  have hM := mul_le_mul_of_nonneg_left hg (sq_nonneg η)
  linarith

lemma distSq_nonneg (p q : ι → ℚ) : 0 ≤ distSq p q :=
  sum_nonneg (fun i _ => sq_nonneg _)

lemma distSq_radius {a b : ι → ℚ} {R : ℚ} (hR : 0 ≤ R)
    (h : ∀ i, |a i - b i| ≤ R) :
    distSq a b ≤ (Fintype.card ι : ℚ) * R^2 := by
  unfold distSq
  calc
    _ ≤ ∑ _i : ι, R^2 := by
      apply sum_le_sum
      intro i _
      have h' := abs_le.mp (h i)
      nlinarith [mul_nonneg (show 0 ≤ R - (a i-b i) by linarith)
        (show 0 ≤ R + (a i-b i) by linarith)]
    _ = _ := by simp

/-- Summing N update inequalities, indexed 0..N-1. The scalar term
v i denotes f(J_i,z)-psi(q_i), and is exactly the gradient dot product. -/
theorem phase_sum {N : ℕ} {cap : ι → ℚ} {η M : ℚ}
    {q : ℕ → ι → ℚ} {g : ℕ → ι → ℚ} {z : ι → ℚ} (hz : box cap z)
    (hu : ∀ i < N, q (i+1) = update cap η (q i) (g i))
    (hg : ∀ i < N, dot (g i) (g i) ≤ M) :
    2*η*(∑ i ∈ range N, dot (g i) (fun j => z j - q i j)) ≤
      distSq (q 0) z - distSq (q N) z + (N : ℚ)*η^2*M := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have hprev := ih (fun i hi => hu i (by omega)) (fun i hi => hg i (by omega))
    have hstep := step_bound (q := q N) (η := η) hz (hg N (by omega))
    rw [← hu N (by omega)] at hstep
    linarith

/-- With the manuscript's exact choices, the two phase-error terms
sum to Delta/2. This statement includes the degree bound M. -/
theorem phase_constants (r M Δ : ℚ) (hr : 0 < r) (hM : 0 < M) (hΔ : 0 < Δ) :
    r*(r*Δ/2)^2/(2*(Δ/(2*M))*(r^3*M)) +
      (Δ/(2*M))*M/2 = Δ/2 := by
  field_simp
  <;> ring

/-- Generic phase bound against any nearby comparator. -/
theorem phase_bound {N : ℕ} {cap : ι → ℚ} {η M R B : ℚ}
    {q : ℕ → ι → ℚ} {g : ℕ → ι → ℚ} {z : ι → ℚ}
    (hN : 0 < N) (hη : 0 < η) (hR : 0 ≤ R) (hz : box cap z)
    (hnear : ∀ i, |q 0 i - z i| ≤ R)
    (hu : ∀ i < N, q (i+1) = update cap η (q i) (g i))
    (hg : ∀ i < N, dot (g i) (g i) ≤ M)
    (hB : (∑ i ∈ range N, dot (g i) (fun j => z j - q i j)) =
      (N : ℚ)*B) :
    B ≤ (Fintype.card ι : ℚ)*R^2/(2*η*N) + η*M/2 := by
  have hsum := phase_sum hz hu hg
  rw [hB] at hsum
  have hdist := distSq_radius hR hnear
  have hzero := distSq_nonneg (q N) z
  have hn : (0 : ℚ) < N := by exact_mod_cast hN
  have hdiv : 0 < 2*η*(N : ℚ) := by positivity
  calc
    B ≤ ((Fintype.card ι : ℚ)*R^2+(N : ℚ)*η^2*M)/(2*η*N) := by
      apply (le_div_iff₀ hdiv).mpr
      linarith
    _ = _ := by field_simp

/-- When the optimum is integral (after the manuscript's encoding),
a lower bound within less than one recovers its exact value. -/
theorem recover_integer {opt : ℤ} {ψ Δ : ℚ} (hlo : ψ ≤ opt)
    (hhi : (opt : ℚ) - ψ ≤ Δ) (hΔ : Δ < 1) :
    ⌈ψ⌉ = opt := by
  apply le_antisymm (Int.ceil_le.mpr hlo)
  have hh : (opt : ℚ) < ψ+1 := by linarith
  have hc : ψ ≤ (⌈ψ⌉ : ℤ) := Int.le_ceil ψ
  have : (opt : ℚ) < (⌈ψ⌉ : ℤ) + 1 := by linarith
  have hh' : opt < ⌈ψ⌉ + 1 := by exact_mod_cast this
  omega

end PCTSP.ProjectedGradientV12
