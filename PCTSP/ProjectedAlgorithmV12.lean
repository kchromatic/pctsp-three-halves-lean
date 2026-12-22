module

public import PCTSP.ProjectedPhaseV12
public import PCTSP.Grid

@[expose] public section

/-! Further mathematical invariants for Appendix C's algorithm:
ordinary join oracle equivalence, initial gap, finite-phase exact
value recovery, and a fixed denominator for executed updates. -/
namespace PCTSP.ProjectedBoxV12
open Finset Model ProjectedGradientV12
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
variable {l : E → ℚ} {p c : Finset V → ℚ} {Δ opt : ℚ}

def ordinaryLen (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (p : Finset V → ℚ) (e : E) := l e + Second.load g U p e

lemma affine_ordinary (z : E → ℚ) :
    affine g l U p z = cost (ordinaryLen g l U p) z - 2*∑ C ∈ U, p C := by
  have h : cost (ordinaryLen g l U p) z = cost l z + ∑ C ∈ U, p C * mass z (g.cut C) := by
    rw [← Second.sum_load]
    simp [ordinaryLen,cost,add_mul,sum_add_distrib]
  rw [h]
  unfold affine rates
  simp only [mul_sub,sum_sub_distrib,mul_comm (p _) 2,← mul_sum]
  ring

lemma ordinaryLen_nn (hl : ∀ e, 0 ≤ l e) (hp : ∀ C ∈ U, 0 ≤ p C) :
    ∀ e, 0 ≤ ordinaryLen g l U p e := by
  intro e
  apply add_nonneg (hl e)
  apply sum_nonneg
  intro C hC
  split_ifs
  · exact hp C hC
  · exact le_rfl

/-- An ordinary minimum-length T-join with the adjusted nonnegative
lengths is precisely an affine minimizer; it may be pruned to a forest. -/
theorem affine_minimizer (hl : ∀ e, 0 ≤ l e) (hp : ∀ C ∈ U, 0 ≤ p C)
    (J₀ : Finset E) (hJ₀ : Join g T J₀) :
    ∃ J, Join g T J ∧ Minimal g T J ∧
      (∀ H, Join g T H → affine g l U p (ind J) ≤ affine g l U p (ind H)) := by
  obtain ⟨J,hJ,hmin⟩ := optimal_join (U := ∅) (dur := fun _ => 0)
    hJ₀ (ordinaryLen_nn hl hp) (by simp)
  refine ⟨J,hJ.1,hmin,?_⟩
  intro H hH
  have hh := hJ.2 H hH
  simp [score] at hh
  rw [affine_ordinary,affine_ordinary]
  exact sub_le_sub_right hh _

lemma affine_weak (hp : ∀ C ∈ U, 0 ≤ p C ∧ p C ≤ c C) (J : Finset E) :
    affine g l U p (ind J) ≤ score g l U c J := by
  unfold affine score rates
  apply add_le_add_right
  apply sum_le_sum
  intro C hC
  have hh := hp C hC
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hh.1).trans
    (mul_le_mul_of_nonneg_right hh.2 (le_max_right _ _))

/-- The initial error at price zero is bounded by the manuscript's
m times the sum of all tolls. -/
theorem initial_gap {J₀ : Finset E}
    (hmin : ∀ H, Join g T H → cost l (ind J₀) ≤ cost l (ind H))
    (hopt : opt ≤ score g l U c J₀)
    (hc : ∀ C ∈ U, 0 ≤ c C) :
    ∀ H, Join g T H →
      opt - (Fintype.card E : ℚ)*(∑ C ∈ U, c C) ≤ affine g l U (fun _ => 0) (ind H) := by
  intro H hH
  have hsum : ∑ C ∈ U, c C * max (mass (ind J₀) (g.cut C)-2) 0 ≤
      (Fintype.card E : ℚ)*(∑ C ∈ U, c C) := by
    rw [mul_sum]
    apply sum_le_sum
    intro C hC
    rw [mul_comm (Fintype.card E : ℚ)]
    apply mul_le_mul_of_nonneg_left _ (hc C hC)
    rw [mass_ind]
    have hm : ((J₀ ∩ g.cut C).card : ℚ) ≤ Fintype.card E := by exact_mod_cast (card_le_univ _)
    exact max_le (by linarith) (by positivity)
  have hh := hmin H hH
  unfold score at hopt
  simp [affine]
  linarith

/-- If every tested forest is a true affine minimizer, the phase
theorem advances the full lower-bound invariant on all joins. -/
theorem phase_minimum_gap (hr : 0 < U.card) (hΔ : 0 < Δ)
    (hp : ∀ A ∈ U, 0 ≤ p A ∧ p A ≤ c A)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hl : ∀ e, 0 ≤ l e)
    (hf : Contraction.FreeInterior g U l)
    (hstart : ∀ J, Join g T J → opt-Δ ≤ affine g l U p (ind J))
    (hopt : ∀ J, Join g T J → opt ≤ score g l U c J)
    (q : ℕ → Finset V → ℚ) (J : ℕ → Finset E)
    (hq0 : ∀ C ∈ U, q 0 C = p C)
    (hj : ∀ i < N U E, Join g T (J i))
    (hmin : ∀ i < N U E, ∀ H, Join g T H →
      affine g l U (q i) (ind (J i)) ≤ affine g l U (q i) (ind H))
    (hupdate : ∀ i < N U E, ∀ C ∈ U,
      q (i+1) C = clip (c C) (q i C + Δ/(2*(M U E : ℚ))*rates g (ind (J i)) C)) :
    ∃ i < N U E, ∀ H, Join g T H → opt-Δ/2 ≤ affine g l U (q i) (ind H) := by
  obtain ⟨i,hi,hb⟩ := phase_halves hr hΔ hp lam ht hl hf hstart hopt q J hq0 hj hupdate
  exact ⟨i,hi,fun H hH => hb.trans (hmin i hi H hH)⟩

/-- Starting with Delta=2^k, k+1 phases suffice to attain Delta<1. -/
theorem halving_count (k : ℕ) :
    (2:ℚ)^k / (2:ℚ)^(k+1) = 1/2 := by rw [pow_succ]; field_simp

/-- Every rate is integral even before using the terminal-free parity. -/
lemma rate_integral (J : Finset E) (C : Finset V) :
    ∃ n : ℤ, rates g (ind J) C = n := by
  refine ⟨((J ∩ g.cut C).card : ℤ)-2,?_⟩
  simp [rates,mass_ind]

/-- At every executed update with integral Delta and caps, all prices
remain on the common 1/(2M) lattice. -/
theorem update_lattice {m : ℕ} (hm : 0 < m) {d a : ℤ} {q : ℚ} {k : ℤ}
    (hq : q*(2*m : ℚ) = k) (v : ℤ) :
    ∃ t : ℤ, clip (a : ℚ) (q + (d : ℚ)/(2*m)*v)*(2*m : ℚ) = t := by
  have hn : (2*(m : ℚ)) ≠ 0 := by positivity
  have h : (q+(d : ℚ)/(2*m)*v)*(2*m : ℚ) = ((k+d*v : ℤ) : ℚ) := by
    push_cast
    field_simp
    linarith
  unfold clip
  by_cases hx : (q+(d : ℚ)/(2*m)*v) ≤ 0
  · rw [max_eq_left hx]
    by_cases ha : (a : ℚ) ≤ 0
    · rw [min_eq_left ha]
      exact ⟨a*(2*m : ℕ),by push_cast; ring⟩
    · rw [min_eq_right (le_of_not_ge ha)]
      exact ⟨0,by simp⟩
  · rw [max_eq_right (le_of_not_ge hx)]
    by_cases ha : (a : ℚ) ≤ q+(d : ℚ)/(2*m)*v
    · rw [min_eq_left ha]
      exact ⟨a*(2*m : ℕ),by push_cast; ring⟩
    · rw [min_eq_right (le_of_not_ge ha)]
      exact ⟨k+d*v,h⟩

/-- Starting in the original price box, every tested price and the
last update remain in that box. -/
theorem phase_prices_feasible (hp : ∀ A ∈ U, 0 ≤ p A ∧ p A ≤ c A)
    (q : ℕ → Finset V → ℚ) (J : ℕ → Finset E)
    (hq0 : ∀ C ∈ U, q 0 C = p C)
    (hupdate : ∀ i < N U E, ∀ C ∈ U,
      q (i+1) C = clip (c C) (q i C + Δ/(2*(M U E : ℚ))*rates g (ind (J i)) C)) :
    ∀ i ≤ N U E, ∀ C ∈ U, 0 ≤ q i C ∧ q i C ≤ c C := by
  intro i hi C hC
  cases i with
  | zero => rw [hq0 C hC]; exact hp C hC
  | succ i =>
    rw [hupdate i (by omega) C hC]
    exact clip_box ((hp C hC).1.trans (hp C hC).2)

/-- The exact final optimization value is the ceiling of a tested
affine minimum once the maintained gap falls below one. -/
theorem exact_value {o : ℤ} {J₀ J : Finset E} (hJ₀ : Join g T J₀)
    (hopt : score g l U c J₀ = o)
    (hmin : ∀ H, Join g T H → affine g l U p (ind J) ≤ affine g l U p (ind H))
    (hgap : (o : ℚ)-Δ ≤ affine g l U p (ind J))
    (hp : ∀ A ∈ U, 0 ≤ p A ∧ p A ≤ c A)
    (hΔ : Δ < 1) :
    ⌈affine g l U p (ind J)⌉ = o := by
  have hh := (hmin J₀ hJ₀).trans (affine_weak hp J₀)
  rw [hopt] at hh
  exact recover_integer hh (by linarith) hΔ

end PCTSP.ProjectedBoxV12

#print axioms PCTSP.ProjectedBoxV12.nearbox_fractional
#print axioms PCTSP.ProjectedBoxV12.phase_halves
#print axioms PCTSP.ProjectedBoxV12.phase_minimum_gap
#print axioms PCTSP.ProjectedBoxV12.initial_gap
#print axioms PCTSP.ProjectedBoxV12.update_lattice
#print axioms PCTSP.ProjectedGradientV12.recover_integer
#print axioms PCTSP.ProjectedBoxV12.phase_prices_feasible
#print axioms PCTSP.ProjectedBoxV12.exact_value
