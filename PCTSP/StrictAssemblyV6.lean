module

public import Mathlib.Data.Rat.Cast.Lemmas
public import PCTSP.TwoBudgets
public import PCTSP.MainAlgorithmV6

@[expose] public section

/-! Strict transfer directly from the v6 undirected accounting. -/
namespace PCTSP.TwoBudgets
open Finset Model Transfer
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
/-- Pointwise transfer using the same threshold for the budget choice
and for the walk supplied by metric rounding. -/
theorem point_v6 {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : MetricRounding V ε) {g : Graph V E} {r : V}
    {c x : E → ℚ} {π y : V → ℚ} (conn : Connected g)
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) (p : Feasible g r x y) :
    ∃ W n, Walk g r r W n ∧ value c π W n ≤ (3/2 - ε^3/16) * lp c π y x := by
  let η := ε/2
  have heq : ε = 2*η := by unfold η; ring
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 := by unfold η; linarith
  obtain ⟨a⟩ := exists_run_epigraph_v6 r conn hc hp (budget_nonneg hη.le y π hp)
  have ha : value c π a.W a.output ≤
      3/2 * (cost c x + penalty y π) - η/(1+η) * lowPenalty η y π := by
    refine (a.bound_v6 p).trans ?_
    rw [mul_add,add_sub_assoc]
    exact add_le_add le_rfl (first_estimate hη.le y π a.K p.hy1 hp)
  obtain ⟨W,n,hw,hv,hl⟩ := route_of_metric conn hc he' metric r
    (high η y) (scale η x) (root_high hη.le p.hyr)
    (scale_nonneg (sub_pos.mpr hη') p.hx) (high_cuts (sub_pos.mpr hη') p.hcut)
  have hb : value c π W n ≤ (3/2 - η/2) * cost c x + lowPenalty η y π / η := by
    have hL : 0 ≤ cost c x := sum_nonneg fun e _ => mul_nonneg (hc e) (p.hx e)
    rw [cost_scale,heq] at hl
    have hh : (∑ v, if v ∈ W then (0 : ℚ) else π v) ≤ missedBound η y π := by
      apply sum_le_sum
      intro v _
      by_cases h : 1 - η ≤ y v
      · rw [ite_eq_left (hv (mem_high.mpr h)),ite_eq_left h]
      · rw [ite_eq_right h]; split; exact hp v; exact le_rfl
    exact add_le_add (hl.trans (travel hη' hL)) (hh.trans (missed hη y π hp))
  have hh := combine hη hη' (penalty_nonneg p.hy1 hp) (low_le η y π p.hy1 hp) ha hb
  rw [← heq] at hh
  by_cases h : value c π a.W a.output ≤ value c π W n
  · rw [min_eq_left h] at hh
    exact ⟨a.W,a.output,a.walk,hh⟩
  rw [min_eq_right (not_le.mp h).le] at hh
  exact ⟨W,n,hw,hh⟩

/-- The selected walk works against every real point of the cut LP. -/
theorem strict_real_v6 {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : MetricRounding V ε)
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧ ∀ x y, RealFeasible g r x y →
      (value c π W n : ℝ) ≤ (3/2 - (ε : ℝ)^3/16) * realLP c π y x := by
  obtain ⟨x,y,hf,hmin⟩ := lp_real_min g r hc hp
  obtain ⟨W,n,hw,hb⟩ := point_v6 he he' metric conn hc hp hf
  have hnn : 0 ≤ 3/2 - (ε : ℝ)^3/16 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ (ε : ℝ) by exact_mod_cast he.le)
      (show (ε : ℝ) ≤ 1/2 by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr he') 3
    linarith
  refine ⟨W,n,hw,fun x' y' p => ?_⟩
  have hh : (value c π W n : ℝ) ≤ (3/2 - (ε : ℝ)^3/16) * (lp c π y x : ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hb
  exact hh.trans (mul_le_mul_of_nonneg_left (hmin x' y' p) hnn)

end PCTSP.TwoBudgets
