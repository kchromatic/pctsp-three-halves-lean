module

public import PCTSP.Basic

@[expose] public section

/-!
The second growth: comparison at arbitrary heights.

All costs and spends are rational, all index sets are finite. The same growth
data serve every comparison point. In particular neither the heights nor the
comparison edges occur in the record of a run.
-/
namespace PCTSP.Second

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Load on an edge, obtained by adding the active durations of the cuts
containing it. -/
def load (g : Graph V E) (sets : Finset (Finset V)) (dur : Finset V → ℚ) (e : E) : ℚ :=
  ∑ S ∈ sets, if e ∈ g.cut S then dur S else 0

omit [Fintype V] in
/-- Swap the sum on edges for the sum on components. -/
theorem sum_load (g : Graph V E) (sets : Finset (Finset V)) (dur : Finset V → ℚ)
    (x : E → ℚ) :
    cost (load g sets dur) x = ∑ S ∈ sets, dur S * mass x (g.cut S) := by
  unfold cost load
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  unfold mass
  rw [Finset.mul_sum]
  have h : (Finset.univ.filter (fun e => e ∈ g.cut S)) = g.cut S := by ext; simp
  conv_rhs => rw [← h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ g.cut S <;> simp [he]

/-- Local accounting data for the second growth and its attachments.
The field 'attach' is Lemma 3.2 specialized to the attachment forest.
No optimality or cut comparison against a fractional point is assumed here. -/
structure Data (g : Graph V E) (K W : Finset V) (c : E → ℚ) (π : V → ℚ)
    (J F : E → ℚ) where
  sets : Finset (Finset V)
  dur : Finset V → ℚ
  pay : Finset V → V → ℚ
  ent : Finset V → ℚ
  outside : ∀ S ∈ sets, Disjoint S K
  payNonneg : ∀ S ∈ sets, ∀ v, 0 ≤ pay S v
  payLocal : ∀ S ∈ sets, ∀ v, v ∉ S → pay S v = 0
  time : ∀ S ∈ sets, (∑ v, pay S v) = dur S
  budget : ∀ v, (∑ S ∈ sets, pay S v) ≤ π v / 4
  exhausted : ∀ v, v ∉ W → (∑ S ∈ sets, pay S v) = π v / 4
  erased : ∀ S ∈ sets, ∀ v, v ∉ W → pay S v ≠ 0 → Disjoint S W
  loadBound : ∀ e, load g sets dur e ≤ c e
  entry : ∀ S ∈ sets, ent S ≤ 1
  noEntry : ∀ S ∈ sets, Disjoint S W → ent S = 0
  joinEndpoints : ∀ e, J e ≠ 0 → g.a e ∈ W ∧ g.b e ∈ W
  marked : ∀ S ∈ sets, ∀ e, J e ≠ 0 → g.a e ∈ S ∨ g.b e ∈ S → ent S = 0
  attach : cost c F ≤ 2 * ∑ S ∈ sets, dur S * ent S

variable {g : Graph V E} {K W : Finset V} {c : E → ℚ} {π : V → ℚ} {J F : E → ℚ}
    {y : V → ℚ} {z : E → ℚ}

namespace Data
variable (d : Data g K W c π J F)

theorem dur_nonneg (S : Finset V) (hS : S ∈ d.sets) : 0 ≤ d.dur S := by
  rw [← d.time S hS]
  exact Finset.sum_nonneg fun v _ => d.payNonneg S hS v

/-- Equation (13). -/
def reduced (e : E) : ℚ := c e - load g d.sets d.dur e

theorem reduced_nonneg (e : E) : 0 ≤ d.reduced e :=
  sub_nonneg.mpr (d.loadBound e)

/-- Nonlinear objective, written on edge vectors (including fractional ones).
On a join with even crossing counts this is the objective of Theorem 5.1. -/
def obj (x : E → ℚ) : ℚ :=
  cost d.reduced x + ∑ S ∈ d.sets, d.dur S * max (mass x (g.cut S) - 2) 0

/-- Length when charging p S per crossing, i.e. half the price per passage. -/
def priced (p : Finset V → ℚ) (e : E) : ℚ :=
  d.reduced e + load g d.sets p e

theorem priced_nonneg (p : Finset V → ℚ) (hp : ∀ S ∈ d.sets, 0 ≤ p S)
    (e : E) : 0 ≤ d.priced p e := by
  apply add_nonneg (d.reduced_nonneg e)
  apply Finset.sum_nonneg
  intro S hS
  split_ifs
  · exact hp S hS
  · exact le_rfl

theorem priced_cost (p : Finset V → ℚ) (x : E → ℚ) :
    cost (d.priced p) x = cost d.reduced x + ∑ S ∈ d.sets, p S * mass x (g.cut S) := by
  rw [← sum_load]
  simp only [cost, priced, add_mul, Finset.sum_add_distrib]

/-- One-sided inequality valid also for vectors that are not joins. -/
theorem affine_le (p : Finset V → ℚ) (hp : ∀ S ∈ d.sets, 0 ≤ p S ∧ p S ≤ d.dur S)
    (x : E → ℚ) :
    cost (d.priced p) x ≤ d.obj x + 2 * ∑ S ∈ d.sets, p S := by
  rw [d.priced_cost, obj, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro S hS
  obtain ⟨hl,hu⟩ := hp S hS
  have hh : p S * (mass x (g.cut S) - 2) ≤ d.dur S * max (mass x (g.cut S) - 2) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hl).trans
      (mul_le_mul_of_nonneg_right hu (le_max_right _ _))
  linarith

end Data

/-- Equation (12) from one supporting price vector and ordinary linear
domination. The latter is where the T-join polyhedron theorem is used. -/
theorem fractional (d : Data g K W c π J F) (joins : (E → ℚ) → Prop)
    (p : Finset V → ℚ) (hp : ∀ S ∈ d.sets, 0 ≤ p S ∧ p S ≤ d.dur S)
    (hprice : ∀ X, joins X → d.obj J + 2 * ∑ S ∈ d.sets, p S ≤ cost (d.priced p) X)
    (hdom : ∀ l : E → ℚ, (∀ e, 0 ≤ l e) → ∃ X, joins X ∧ cost l X ≤ cost l z) :
    d.obj J ≤ d.obj z := by
  obtain ⟨X,hX,hcost⟩ := hdom (d.priced p) (d.priced_nonneg p fun S hS => (hp S hS).1)
  exact le_of_add_le_add_right ((hprice X hX).trans (hcost.trans (d.affine_le p hp z)))

namespace Data
variable (d : Data g K W c π J F)

/-- Amount restored when converting the discounted objective back to c. -/
def restore (x : E → ℚ) (S : Finset V) : ℚ :=
  d.dur S * min (mass x (g.cut S)) 2

theorem cost_eq (x : E → ℚ) : cost c x = d.obj x + ∑ S ∈ d.sets, d.restore x S := by
  have hbase : cost d.reduced x = cost c x - ∑ S ∈ d.sets, d.dur S * mass x (g.cut S) := by
    rw [← sum_load]
    simp only [cost, reduced, sub_mul, Finset.sum_sub_distrib]
  rw [obj, hbase, add_assoc, ← Finset.sum_add_distrib]
  have hsum : (∑ S ∈ d.sets,
      (d.dur S * max (mass x (g.cut S) - 2) 0 + d.restore x S)) =
      ∑ S ∈ d.sets, d.dur S * mass x (g.cut S) := by
    apply Finset.sum_congr rfl
    intro S _
    unfold restore
    rw [← mul_add]
    by_cases h : mass x (g.cut S) ≤ 2
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), zero_add]
    · have h' := le_of_not_ge h
      rw [min_eq_right h', max_eq_left (sub_nonneg.mpr h'), sub_add_cancel]
  rw [hsum, sub_add_cancel]

/-- The extra unused half of a hit component's fourfold budget. -/
def credit (S : Finset V) : ℚ :=
  if 0 < mass J (g.cut S) then 2 * d.dur S else 0

/-- Equation (14) for the crossing counts of a join. -/
theorem hit_eq (hJ : ∀ S ∈ d.sets, mass J (g.cut S) = 0 ∨ 2 ≤ mass J (g.cut S)) :
    cost c J = d.obj J + ∑ S ∈ d.sets, d.credit S := by
  rw [d.cost_eq J]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  unfold restore credit
  rcases hJ S hS with h|h
  · simp [h]
  · have hp : 0 < mass J (g.cut S) := by linarith
    rw [min_eq_right h, ite_eq_left hp, mul_comm]


/-- Each unit of active time can be given the height of its payer. -/
theorem rebate (S : Finset V) (hS : S ∈ d.sets)
    (hy : ∀ v, y v ≤ 1)
    (hz : ∀ C : Finset V, Disjoint C K → ∀ v ∈ C, y v ≤ mass z (g.cut C)) :
    ∑ v, d.pay S v * y v ≤ d.restore z S := by
  rw [restore, ← d.time S hS, sum_mul]
  apply sum_le_sum
  intro v _
  by_cases hv : v ∈ S
  · exact mul_le_mul_of_nonneg_left
      (le_min (hz S (d.outside S hS) v hv) ((hy v).trans (by norm_num))) (d.payNonneg S hS v)
  · simp [d.payLocal S hS v hv]

/-- Penalties outside W, apportioned to the sets in which they were spent. -/
def missed (S : Finset V) : ℚ := ∑ v, if v ∈ W then 0 else 4 * d.pay S v

theorem missed_eq : (∑ v, if v ∈ W then 0 else π v) = ∑ S ∈ d.sets, d.missed S := by
  unfold missed
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ W
  · simp [hv]
  · simp only [ite_eq_right hv, ← Finset.mul_sum, d.exhausted v hv]
    ring

theorem missed_le (S : Finset V) (hS : S ∈ d.sets) : d.missed S ≤ 4 * d.dur S := by
  rw [missed, ← d.time S hS, Finset.mul_sum]
  apply sum_le_sum
  intro v _
  split_ifs
  · exact mul_nonneg (by norm_num) (d.payNonneg S hS v)
  · exact le_rfl

theorem missed_zero (S : Finset V) (hS : S ∈ d.sets) (hit : ¬ Disjoint S W) :
    d.missed S = 0 := by
  apply sum_eq_zero
  intro v _
  split_ifs with hv
  · rfl
  · have zero : d.pay S v = 0 := by
      by_contra hn
      exact hit (d.erased S hS v hv hn)
    rw [zero, mul_zero]

theorem cross_cases (S : Finset V) (hS : S ∈ d.sets) :
    mass J (g.cut S) = 0 ∨ (¬ Disjoint S W ∧ d.ent S = 0) := by
  by_cases hz : ∀ e ∈ g.cut S, J e = 0
  · exact Or.inl (sum_eq_zero hz)
  · push_neg at hz
    obtain ⟨e,he,hne⟩ := hz
    have hor : g.a e ∈ S ∨ g.b e ∈ S := by
      rcases (mem_filter.mp he).2 with h|h
      · exact .inl h.1
      · exact .inr h.1
    refine Or.inr ⟨?_, d.marked S hS e hne hor⟩
    intro hd
    obtain ⟨ha,hb⟩ := d.joinEndpoints e hne
    exact hor.elim (fun h => disjoint_left.mp hd h ha) (fun h => disjoint_left.mp hd h hb)

/-- A single fourfold budget cannot be needed simultaneously by two of
the three uses: passage, attachment, or penalty. The positive credit for a
passage is kept explicitly. -/
theorem charge (S : Finset V) (hS : S ∈ d.sets) :
    d.restore J S + 4 * (d.dur S * d.ent S) + d.missed S + d.credit S ≤ 4 * d.dur S := by
  have hn := d.dur_nonneg S hS
  rcases d.cross_cases S hS with h|⟨hit,he⟩
  · have hr : d.restore J S = 0 := by simp [restore, h]
    have hc : d.credit S = 0 := by simp [credit, h]
    rw [hr, hc]
    by_cases hd : Disjoint S W
    · simpa [d.noEntry S hS hd] using d.missed_le S hS
    · rw [d.missed_zero S hS hd]
      linarith only [mul_le_mul_of_nonneg_left (d.entry S hS) hn]
  · rw [he, d.missed_zero S hS hit]
    have hr : d.restore J S ≤ d.dur S * 2 :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hn
    unfold credit
    split_ifs <;> linarith only [hn, hr]

theorem component (S : Finset V) (hS : S ∈ d.sets)
    (hy : ∀ v, y v ≤ 1)
    (hz : ∀ C : Finset V, Disjoint C K → ∀ v ∈ C, y v ≤ mass z (g.cut C)) :
    d.restore J S + 4 * (d.dur S * d.ent S) + d.missed S + d.credit S ≤
      d.restore z S + ∑ v, d.pay S v * (4 - y v) := by
  have hs : (∑ v, d.pay S v * (4 - y v)) = d.dur S * 4 - ∑ v, d.pay S v * y v := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, d.time S hS]
  rw [hs]
  linarith only [d.rebate S hS hy hz, d.charge S hS]

theorem vertex_charges (hy : ∀ v, y v ≤ 1) :
    (∑ S ∈ d.sets, ∑ v, d.pay S v * (4 - y v)) ≤
      ∑ v, if v ∈ K then 0 else (1 - y v / 4) * π v := by
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  by_cases hv : v ∈ K
  · rw [ite_eq_left hv]
    refine le_of_eq (sum_eq_zero fun S hS => ?_)
    have hvS : v ∉ S := fun hs => disjoint_left.mp (d.outside S hS) hs hv
    rw [d.payLocal S hS v hvS, zero_mul]
  · rw [ite_eq_right hv, ← sum_mul]
    refine (mul_le_mul_of_nonneg_right (d.budget v) (show 0 ≤ 4 - y v by linarith [hy v])).trans ?_
    exact le_of_eq (by ring)
end Data

/-- The unreduced estimate keeping the savings from hit sets. -/
theorem bound_strong (d : Data g K W c π J F) (hy : ∀ v, y v ≤ 1)
    (hz : ∀ S : Finset V, Disjoint S K → ∀ v ∈ S, y v ≤ mass z (g.cut S))
    (hfrac : d.obj J ≤ d.obj z) :
    cost c (fun e => J e + 2 * F e) + (∑ v, if v ∈ W then 0 else π v) +
      (∑ S ∈ d.sets, d.credit S) ≤
    cost c z + ∑ v, if v ∈ K then 0 else (1 - y v / 4) * π v := by
  have hcomp := sum_le_sum (s := d.sets) fun S hS => d.component S hS hy hz
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hcomp
  have hm : cost c (fun e => J e + 2 * F e) = cost c J + 2 * cost c F := by
    unfold cost
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro e _
    ring
  linarith only [hm, d.cost_eq J, d.cost_eq z, hfrac, hcomp, d.attach, d.missed_eq,
    d.vertex_charges hy]

/-- The cost inequality of the prize-earning parity correction lemma. -/
theorem bound (d : Data g K W c π J F) (hy : ∀ v, y v ≤ 1)
    (hz : ∀ S : Finset V, Disjoint S K → ∀ v ∈ S, y v ≤ mass z (g.cut S))
    (hfrac : d.obj J ≤ d.obj z) :
    cost c (fun e => J e + 2 * F e) + (∑ v, if v ∈ W then 0 else π v) ≤
    cost c z + ∑ v, if v ∈ K then 0 else (1 - y v / 4) * π v := by
  have hcred : 0 ≤ ∑ S ∈ d.sets, d.credit S := by
    apply sum_nonneg
    intro S hS
    unfold Data.credit
    split_ifs
    · exact mul_nonneg (by norm_num) (d.dur_nonneg S hS)
    · exact le_rfl
  exact (le_add_of_nonneg_right hcred).trans (bound_strong d hy hz hfrac)

end PCTSP.Second
