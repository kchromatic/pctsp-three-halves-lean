module

public import PCTSP.RoutingSavingsV13

@[expose] public section

/-! Amplification with an explicit finite iteration count independent of the
number of prescribed pairs. The PCTSP subroutine is the only input. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}
variable {ps qs rs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}
variable {π : V → ℚ} {ρ δ : ℚ}
variable {j u m : V × V → ℕ} {a b x y : V} {e : V × V} {A X : Finset V}
variable {I B : Finset V} {h k : ℕ} {β : ℚ} {cities : List V}

variable {η : ℚ} {R : Root V} {F : Family V}

def limit (η : ℚ) (k : ℕ) := ⌈14*k/η⌉₊
def steps (η : ℚ) := ⌈120/η^2⌉₊

theorem limit_mul (he : 0 < η) {q : ℕ} (hq : q ≤ k) {b : ℚ} (hb : 0 ≤ b) :
    14*q*(b / (limit η k + 1 : ℚ)) ≤ η*b := by
  have hc : 14*(k:ℚ)/η ≤ (limit η k : ℚ) := Nat.le_ceil _
  rw [div_le_iff₀ he] at hc
  have hq' : (q : ℚ) ≤ k := by exact_mod_cast hq
  have hu : 14*q ≤ η * (limit η k + 1 : ℚ) := by linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hu hb]

def first (cities : List V) (d : V → V → ℚ) (η : ℚ) (R : Root V) :
    Family V := fun k => basic cities d R (limit η k) k

theorem first_bound (hall : ∀ x, x ∈ cities) (hd : Split.Metric d)
    (hr : RootCorrect d ρ R) (hr1 : 1 ≤ ρ) (hr2 : ρ ≤ 3/2) (he : 0 < η)
    (hn : ∀ x, 0 ≤ π x) (p : Paths (pairs V) ps W n) (hl : ps.length ≤ k) :
    score d π (first cities d η R k π ps) ≤
      (ρ+η/2)*(travel d n + fee π W) + 6*bill d (paidEdges d (starts ps) n (limit η k)) n := by
  let b := travel d n + fee π W
  let δ := b / (limit η k + 1 : ℚ)
  have hb : 0 ≤ b := add_nonneg (travel_nn hd n) (fee_nn hn W)
  have hp : (0:ℚ) < limit η k + 1 := by positivity
  have hδ : travel d n / (limit η k + 1 : ℚ) ≤ δ :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (fee_nn hn _)) hp.le
  have hmul := (div_le_iff₀ hp).mp hδ
  rw [mul_comm] at hmul
  apply (basic_bound hall hd hn hr hr1 hδ p hl Subset.rfl hmul).trans
  let s := bill d (paidEdges d (starts ps) n (limit η k)) n
  have hs : 0 ≤ s := bill_nonneg hd _ _
  have hx : 0 ≤ 3*s + 4*ps.length*δ :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (div_nonneg hb hp.le))
  have hq : 14*ps.length*δ ≤ η*b := limit_mul he hl hb
  change allowance ρ δ b s ps.length ≤ (ρ+η/2)*b + 6*s
  unfold allowance
  linarith [mul_le_mul_of_nonneg_right hr2 hx]

theorem first_good (hall : ∀ x, x ∈ cities) (hd : Split.Metric d)
    (hr : RootCorrect d ρ R) (hr1 : 1 ≤ ρ) (hr2 : ρ ≤ 3/2) (he : 0 < η) (he1 : η ≤ 1) :
    Good d 10 (first cities d η R) := by
  intro k π hn ps W n p hl
  have hp := fee_nn hn W
  have ht := travel_nn hd n
  apply (first_bound hall hd hr hr1 hr2 he hn p hl).trans
  have hρ : ρ+η/2 ≤ 2 := by linarith
  linarith [mul_le_mul_of_nonneg_right hρ (add_nonneg ht hp),
    bill_le_travel hd (paidEdges d (starts ps) n (limit η k)) n]

theorem improve_numeric {b s : ℚ} (he : 0 < η) (hr : 1 ≤ ρ) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hβ : ρ+η ≤ β) :
    min ((ρ+η/2)*b + 6*s) (β*b - (β-1)*s) ≤ max (ρ+η) (β - η^2/12)*b := by
  by_cases h : 12*s ≤ η*b
  · apply (min_le_left _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
    linarith
  · apply (min_le_right _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hb)
    have h' : η ≤ β-1 := by linarith
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) he.le,
      mul_le_mul_of_nonneg_right h' hs]

def improve (cities : List V) (d : V → V → ℚ) (η : ℚ) (R : Root V)
    (F : Family V) : Family V := fun k π ps =>
  cheaper d π (first cities d η R k π ps) (dynamic cities d (limit η k) F k π ps)

theorem improve_good (hall : ∀ x, x ∈ cities) (hd : Split.Metric d)
    (hr : RootCorrect d ρ R) (hr1 : 1 ≤ ρ) (hr2 : ρ ≤ 3/2) (he : 0 < η)
    (hβ : ρ+η ≤ β) (hF : Good d β F) :
    Good d (max (ρ+η) (β - η^2/12)) (improve cities d η R F) := by
  intro k π hn ps W n p hl
  rw [improve,cheaper_score]
  exact (min_le_min (first_bound hall hd hr hr1 hr2 he hn p hl)
    (dynamic_bound hall hd hF hn p hl)).trans
      (improve_numeric he hr1 (add_nonneg (travel_nn hd _) (fee_nn hn _)) (bill_nonneg hd _ _) hβ)


def iterateFamily (cities : List V) (d : V → V → ℚ) (η : ℚ) (R : Root V) : ℕ → Family V
  | 0 => first cities d η R
  | i+1 => improve cities d η R (iterateFamily cities d η R i)

theorem iterate_good (hall : ∀ x, x ∈ cities) (hd : Split.Metric d)
    (hr : RootCorrect d ρ R) (hr1 : 1 ≤ ρ) (hr2 : ρ ≤ 3/2)
    (he : 0 < η) (he1 : η ≤ 1) (i : ℕ) :
    Good d (max (ρ+η) (10-i*η^2/12)) (iterateFamily cities d η R i) := by
  induction i with
  | zero =>
    have hh : ρ+η ≤ 10 := by linarith
    simpa [iterateFamily,max_eq_right hh] using first_good hall hd hr hr1 hr2 he he1
  | succ i ih =>
    have ha := improve_good hall hd hr hr1 hr2 he (le_max_left _ _) ih
    rw [iterateFamily,Nat.cast_succ]
    have hb : (10 - ((i:ℚ)+1)*η^2/12) = 10-i*η^2/12 - η^2/12 := by ring
    rw [hb]
    have hm (x y z : ℚ) : max x y - z = max (x-z) (y-z) := by
      rcases le_total x y with h|h
      · rw [max_eq_right h,max_eq_right (by linarith : x-z ≤ y-z)]
      · rw [max_eq_left h,max_eq_left (by linarith : y-z ≤ x-z)]
    rw [hm] at ha
    simpa [← max_assoc,max_eq_left (sub_le_self (ρ+η) (show 0 ≤ η^2/12 by positivity))] using ha

def multipath (cities : List V) (d : V → V → ℚ) (η : ℚ) (R : Root V) : Family V :=
  iterateFamily cities d η R (steps η)

/-- Fixed-pair prize-collecting routing from a rooted prize-collecting tour
algorithm. No routing theorem or routing oracle is assumed. The comparison
is to every integral family for the original ordered list of pairs. -/
theorem multipath_bound (hall : ∀ x, x ∈ cities) (hd : Split.Metric d)
    (hr : RootCorrect d ρ R) (hr1 : 1 ≤ ρ) (hr2 : ρ ≤ 3/2)
    (he : 0 < η) (he1 : η ≤ 1) :
    Good d (ρ+η) (multipath cities d η R) := by
  have hh : 120/η^2 ≤ (steps η : ℚ) := Nat.le_ceil _
  rw [div_le_iff₀ (by positivity)] at hh
  have hu : 10 - (steps η : ℚ)*η^2/12 ≤ ρ+η := by linarith
  simpa only [multipath,max_eq_left hu] using iterate_good hall hd hr hr1 hr2 he he1 (steps η)

end PCTSP.RoutingReduction
