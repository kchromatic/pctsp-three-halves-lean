module

public import Mathlib.Data.Rat.Cast.Lemmas
public import PCTSP.RealResult
public import PCTSP.UniformResult
public import PCTSP.RealMixed

@[expose] public section

/-! A binary budget transfer: a single threshold for both runs.
Assuming the metric TSP rounding statement at 3/2 - ε, the vertex
prize factor is 3/2 - ε³/16. One finite subdivision then gives
3/2 - ε³/24 for mixed prizes. Both hypotheses and cost comparisons
are mathematical; these statements make no assertion about runtime. -/

namespace PCTSP.TwoBudgets
open Finset Model Transfer
variable {V E : Type}

/-- The first growth needs only two different penalty multipliers. -/
def budget (η : ℚ) (y π : V → ℚ) (v : V) :=
  if 1 - η ≤ y v then 3 * π v / 8 else (3 + η) * π v / (8 * (1 + η))

theorem budget_nonneg {η : ℚ} (hη : 0 ≤ η) (y π : V → ℚ) (hp : ∀ v, 0 ≤ π v)
    (v : V) : 0 ≤ budget η y π v := by
  have := hp v
  unfold budget
  split <;> positivity

def lowPenalty [Fintype V] (η : ℚ) (y π : V → ℚ) :=
  ∑ v, if 1 - η ≤ y v then 0 else (1-y v) * π v

variable [Fintype V]

theorem low_le (η : ℚ) (y π : V → ℚ) (hy : ∀ v, y v ≤ 1) (hp : ∀ v, 0 ≤ π v) :
    lowPenalty η y π ≤ penalty y π := by
  apply sum_le_sum
  intro v _
  split
  · exact mul_nonneg (sub_nonneg.mpr (hy v)) (hp v)
  · exact le_rfl

theorem missed {η : ℚ} (hη : 0 < η) (y π : V → ℚ) (hp : ∀ v, 0 ≤ π v) :
    missedBound η y π ≤ lowPenalty η y π / η := by
  rw [le_div_iff₀ hη]
  unfold missedBound lowPenalty
  rw [sum_mul]
  apply sum_le_sum
  intro v _
  split
  · simp
  · rename_i h
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (hp v)

variable [DecidableEq V] [Fintype E] [DecidableEq E]

/-- At the threshold the two charges for a low vertex coincide. Below
the threshold the charge on the tree dominates the one off the tree. -/
theorem first_estimate {η : ℚ} (hη : 0 ≤ η) (y π : V → ℚ)
    (K : Finset V) (hy : ∀ v, y v ≤ 1) (hp : ∀ v, 0 ≤ π v) :
    (∑ v, if v ∈ K then 4 * (1 - y v) * budget η y π v
      else (1 - y v / 4) * π v - 2 * y v * budget η y π v) ≤
    3/2 * penalty y π - η/(1+η) * lowPenalty η y π := by
  unfold penalty lowPenalty
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro v _
  have hn := mul_nonneg (sub_nonneg.mpr (hy v)) (hp v)
  by_cases hh : 1 - η ≤ y v
  · simp only [budget,ite_eq_left hh]
    split <;> linarith only [hn]
  have hpos : 0 < 1 + η := by linarith
  have hgap := mul_nonneg (show 0 ≤ 1 - y v - η by linarith) (hp v)
  simp only [budget,ite_eq_right hh]
  split
  · apply le_of_eq; field_simp; ring
  · rw [← sub_nonneg]
    refine le_trans (div_nonneg hgap (show 0 ≤ 2*(1+η) by positivity)) ?_
    apply le_of_eq; field_simp; ring

theorem travel {η L : ℚ} (hη : η < 1) (hL : 0 ≤ L) :
    (3/2 - 2*η) * (L/(1-η)) ≤ (3/2 - η/2) * L := by
  rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hη)]
  linarith only [mul_nonneg (sq_nonneg η) hL]

theorem combine {η L P Q A B : ℚ} (hη : 0 < η) (hη' : η < 1)
    (hP : 0 ≤ P) (hQ : Q ≤ P)
    (ha : A ≤ 3/2 * (L+P) - η/(1+η) * Q)
    (hb : B ≤ (3/2 - η/2) * L + Q/η) :
    min A B ≤ (3/2 - (2*η)^3/16) * (L+P) := by
  have h1 : 0 ≤ 1 - η^2 := by nlinarith
  have h2 : 0 < 1+η := by linarith
  calc
    min A B = (1-η^2)*min A B + η^2*min A B := by ring
    _ ≤ (1-η^2)*(3/2*(L+P) - η/(1+η)*Q) + η^2*((3/2 - η/2)*L + Q/η) :=
      add_le_add (mul_le_mul_of_nonneg_left ((min_le_left A B).trans ha) h1)
        (mul_le_mul_of_nonneg_left ((min_le_right A B).trans hb) (sq_nonneg η))
    _ = (3/2 - η^3/2)*L + 3/2*(1-η^2)*P + η^2*Q := by field_simp; ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hQ (sq_nonneg η),
        mul_nonneg (mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hη'.le)) hP]

/-- Pointwise transfer using the same threshold for the budget choice
and for the walk supplied by metric rounding. -/
theorem point {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : MetricRounding V ε) {g : Graph V E} {r : V}
    {c x : E → ℚ} {π y : V → ℚ} (conn : Connected g)
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) (p : Feasible g r x y) :
    ∃ W n, Walk g r r W n ∧ value c π W n ≤ (3/2 - ε^3/16) * lp c π y x := by
  let η := ε/2
  have heq : ε = 2*η := by unfold η; ring
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 := by unfold η; linarith
  obtain ⟨a⟩ := exists_run r conn hc hp (budget_nonneg hη.le y π hp)
  have ha : value c π a.W a.output ≤
      3/2 * (cost c x + penalty y π) - η/(1+η) * lowPenalty η y π := by
    refine (a.bound (domination g a.T) p).trans ?_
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
theorem strict_real {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : MetricRounding V ε)
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧ ∀ x y, RealFeasible g r x y →
      (value c π W n : ℝ) ≤ (3/2 - (ε : ℝ)^3/16) * realLP c π y x := by
  obtain ⟨x,y,hf,hmin⟩ := lp_real_min g r hc hp
  obtain ⟨W,n,hw,hb⟩ := point he he' metric conn hc hp hf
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

theorem at_kko (metric : MetricRounding V Transfer.kko)
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧ ∀ x y, RealFeasible g r x y →
      (value c π W n : ℝ) ≤ (3/2 - (1/10^108)/16) * realLP c π y x := by
  have hh : (Transfer.kko : ℝ)^3 = 1/10^108 := by
    simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      congrArg (fun z : ℚ => (z : ℝ)) kko_cube
  rw [← hh]
  exact strict_real kko_pos kko_range metric g r c π conn hc hp

open Edges
variable {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : ∀ (A : Type) [Fintype A] [DecidableEq A], MetricRounding A ε)
include he he' metric

theorem vertex : VertexBound (3/2 - ε^3/16) := by
  apply extend_bound
  intro V E _ _ _ _ g r c π x y h hc hp p
  obtain ⟨W,n,hw,hb⟩ := point he he' (metric V) h hc hp p
  exact ⟨W,n,hw.tour,hb⟩

/-- Finite subdivision with n = ceil(72 / ε³) internal vertices per edge. -/
theorem mixed_finite : UniformMixed (3/2 - ε^3/24) := by
  have hnn : 0 ≤ 3/2 - ε^3/16 := by linarith [pow_le_pow_left₀ he.le he' 3]
  let n := ⌈72/ε^3⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hsize : 72/ε^3 ≤ (n : ℚ) := Nat.ceil_le.mp le_rfl
  apply (uniform_subdivision (uniform_vertex hnn (vertex he he' metric)) hn).mono
  apply (div_le_iff₀ hn').mpr
  linarith only [(div_le_iff₀ (show 0 < ε^3 by positivity)).mp hsize,
    show 0 < ε^3 by positivity]

theorem mixed_real : RealUniformMixed (3/2 - ε^3/24) :=
  (mixed_finite he he' metric).real (by linarith [pow_le_pow_left₀ he.le he' 3])

/-- The gap bound incurs no finite subdivision loss. -/
theorem mixed_gap : RealUniformMixed (3/2 - ε^3/16) :=
  (uniform_mixed (mixed_of_vertex (vertex he he' metric))).real
    (by linarith [pow_le_pow_left₀ he.le he' 3])

omit he he' metric in
theorem routing_loss (ε : ℚ) : 3/2 - ε^3/16 + ε^3/48 = 3/2 - ε^3/24 := by ring

end PCTSP.TwoBudgets
