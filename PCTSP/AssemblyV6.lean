module

public import PCTSP.GrowthV6
public import PCTSP.Statement

@[expose] public section

/-! Assemble the same growth and join construction using the manuscript
v6 undirected indicator proofs (rather than the older directed-entry
accounting). The output walk is independent of the comparison point. -/
namespace PCTSP.Model
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {r : V} {c x : E → ℚ} {π β y : V → ℚ}
namespace Run
variable (a : Run g r c π β)
/-- Joint estimate for arbitrary first-run budgets. -/
theorem bound_v6 (p : Feasible g r x y) :
    value c π a.W a.output ≤ 3/2 * cost c x + ∑ v,
      if v ∈ a.K then 4 * (1 - y v) * β v
      else (1 - y v / 4) * π v - 2 * y v * β v := by
  obtain ⟨u,hu,_,ho,h₁⟩ := GrowthV6.supplement a.tree p.hx p.hy0 p.hy1 p.hyr p.hcut
  let z := fun e => x e / 2 + u e
  have hz : ∀ e, 0 ≤ z e := fun e => add_nonneg (div_nonneg (p.hx e) (by norm_num)) (hu e)
  have hc : ∀ S, oddCut a.T S → 1 ≤ mass z (g.cut S) := by
    intro S h
    by_cases hr : r ∈ S
    · have h' := both_shores (Join.even a.best.1) h
      simpa only [compl_cut] using ho Sᶜ (by simp [hr]) h'
    · exact ho S hr h
  have hm := a.uniform z hz hc
  have hj (S : Finset V) (hs : S ∈ a.grow.active) :
      mass (Model.ind a.J) (g.cut S) = 0 ∨ 2 ≤ mass (Model.ind a.J) (g.cut S) := by
    have hd : Disjoint a.T S := (a.grow.outside S (mem_filter.mp hs).1 (mem_filter.mp hs).2).symm.mono_left a.tree.terminals
    have hp := a.best.1 S
    rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at hp
    rw [mass_ind]
    by_cases h : (a.J ∩ g.cut S).card = 0
    · simp [h]
    · right
      exact_mod_cast (show 2 ≤ (a.J ∩ g.cut S).card by omega)
  have h₂ := GrowthV6.parity_bound a.scan a.rooted p.hy1 (z := z) (by
    intro S hS v hv
    have hc' := p.hcut S (fun hr => disjoint_left.mp hS hr a.tree.root) v hv
    have hpos : 0 ≤ mass u (g.cut S) := sum_nonneg fun e _ => hu e
    unfold z mass at *
    rw [sum_add_distrib,← Finset.sum_div]
    linarith only [hc',hpos]) hj hm
  have hsum : (∑ v, if v ∈ a.K then 4 * (1 - y v) * β v else -(2 * y v * β v)) +
      (∑ v, if v ∈ a.K then 0 else (1 - y v / 4) * π v) =
      ∑ v, if v ∈ a.K then 4 * (1 - y v) * β v
        else (1 - y v / 4) * π v - 2 * y v * β v := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _; split <;> ring
  unfold value output
  rw [mult_cost,← hsum]
  have hz' : cost c z = cost c x / 2 + cost c u := by
    simp [z,cost,mul_add,← mul_div_assoc,sum_add_distrib,Finset.sum_div]
  linarith only [h₁,h₂,hz']

end Run

/-- Uniform-budget form: a fixed output is compared with every feasible
fractional point, including points not used to define the run. -/
theorem three_halves_v6 (a : Run g r c π (fun v => 3 * π v / 8))
    (hp : ∀ v, 0 ≤ π v) :
    Walk g r r a.W a.output ∧
    ∀ x y, Feasible g r x y → value c π a.W a.output ≤ 3/2 * lp c π y x := by
  refine ⟨a.walk,fun x y p => (a.bound_v6 p).trans ?_⟩
  rw [lp,mul_add,mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro v _
  have h := mul_nonneg (sub_nonneg.mpr (p.hy1 v)) (hp v)
  split <;> linarith only [h]

/-- One actual closed walk, independent of the LP point. -/
theorem pctsp_v6 (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧
      ∀ x y, Feasible g r x y → value c π W n ≤ 3/2 * lp c π y x := by
  obtain ⟨a⟩ := exists_run r conn hc hp (β := fun v => 3 * π v / 8)
    (fun v => div_nonneg (mul_nonneg (by norm_num) (hp v)) (by norm_num))
  exact ⟨a.W,a.output,three_halves_v6 a hp⟩

/-- Comparison with *real* feasible points using the same fixed output
walk and the same rational input data. -/
theorem pctsp_real_v6 (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧
      ∀ x y, RealFeasible g r x y → (value c π W n : ℝ) ≤ 3/2 * realLP c π y x := by
  obtain ⟨x,y,hf,hmin⟩ := lp_real_min g r hc hp
  obtain ⟨W,n,hw,hb⟩ := pctsp_v6 g r c π conn hc hp
  refine ⟨W,n,hw,fun x' y' p => ?_⟩
  have hh : (value c π W n : ℝ) ≤ 3/2 * (lp c π y x : ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (hb x y hf)
  exact hh.trans (mul_le_mul_of_nonneg_left (hmin x' y' p) (by norm_num))


end PCTSP.Model
