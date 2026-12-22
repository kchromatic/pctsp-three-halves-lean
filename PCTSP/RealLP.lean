module

public import PCTSP.Optimum
public import PCTSP.ExtensionLP
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
Comparison to arbitrary real feasible vectors, without a rationality
assumption on their coordinates. Only the input costs and penalties use
rational data. All LP rows, including the objective, are checked at the
real vector and projected with rational Fourier–Motzkin elimination.
-/
namespace PCTSP.Model
open Finset Eliminate
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {g : Graph V E} {r : V} {c : E → ℚ} {π : V → ℚ}
    {x : E → ℝ} {y : V → ℝ} {u : ℝ}

structure RealFeasible (g : Graph V E) (r : V) (x : E → ℝ) (y : V → ℝ) : Prop where
  hx : ∀ e, 0 ≤ x e
  hy0 : ∀ v, 0 ≤ y v
  hy1 : ∀ v, y v ≤ 1
  hyr : y r = 1
  hcut : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ ∑ e ∈ g.cut S, x e

noncomputable def realLP (c : E → ℚ) (π : V → ℚ) (y : V → ℝ) (x : E → ℝ) : ℝ :=
  (∑ e, (c e : ℝ) * x e) + ∑ v, (1 - y v) * (π v : ℝ)

namespace LP

private theorem coord_ext {I : Type} [Fintype I] {w : I → ℝ}
    (j : I) (a b : ℚ) (h : 0 ≤ (a : ℝ) * w j + (b : ℝ)) :
    Safe w u (fun (z : I → ℚ) _ => 0 ≤ a * z j + b) := by
  classical
  refine Safe.row ⟨fun i => if i = j then a else 0,0,b⟩ (fun z t => ?_) ?_
  · simp [eval,ite_mul]
  · simpa [evalExt,apply_ite Rat.cast,ite_mul] using h

private theorem cut_ext (g : Graph V E) (S : Finset V) (v : V)
    (hc : 2 * y v ≤ ∑ e ∈ g.cut S, x e) :
    Safe (Sum.elim x y) u
      (fun z _ => 2 * visits z v ≤ mass (edges z) (g.cut S)) := by
  classical
  refine Safe.row ⟨Sum.elim (fun e => if e ∈ g.cut S then 1 else 0)
    (fun w => if w = v then -2 else 0),0,0⟩ (fun z t => ?_) ?_
  · rw [eval,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',
      mem_univ,ite_true,add_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    unfold mass edges visits
    constructor <;> intro h <;> linarith
  · rw [evalExt,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_one,
      Rat.cast_neg,Rat.cast_ofNat,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',
      mem_univ,ite_true,add_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    linarith only [hc]

theorem feasible_ext (h : RealFeasible g r x y) :
    Safe (Sum.elim x y) u (fun z _ => Feasible g r (edges z) (visits z)) := by
  have hx : Safe (Sum.elim x y) u (fun z _ => ∀ e, 0 ≤ edges z e) := by
    apply Safe.all
    intro e
    simpa [edges] using coord_ext (w := Sum.elim x y) (u := u) (.inl e) 1 0
      (by simpa using h.hx e)
  have hy : Safe (Sum.elim x y) u (fun z _ => ∀ v, 0 ≤ visits z v) := by
    apply Safe.all
    intro v
    simpa [visits] using coord_ext (w := Sum.elim x y) (u := u) (.inr v) 1 0
      (by simpa using h.hy0 v)
  have hy' : Safe (Sum.elim x y) u (fun z _ => ∀ v, visits z v ≤ 1) := by
    apply Safe.all
    intro v
    apply (coord_ext (w := Sum.elim x y) (u := u) (.inr v) (-1) 1
      (by simp; linarith [h.hy1 v])).congr
    intro z t
    unfold visits
    constructor <;> intro h <;> linarith
  have hr : Safe (Sum.elim x y) u (fun z _ => 1 ≤ visits z r) := by
    apply (coord_ext (w := Sum.elim x y) (u := u) (.inr r) 1 (-1)
      (by simp [h.hyr])).congr
    intro z t
    unfold visits
    constructor <;> intro h <;> linarith
  have hc : Safe (Sum.elim x y) u (fun z _ =>
      ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * visits z v ≤ mass (edges z) (g.cut S)) := by
    apply Safe.all
    intro S
    apply Safe.imp
    intro hs
    apply Safe.all
    intro v
    exact Safe.imp fun hv => cut_ext g S v (h.hcut S hs v hv)
  apply (hx.conj (hy.conj (hy'.conj (hr.conj hc)))).congr
  intro z t
  constructor
  · rintro ⟨he,h0,h1,hroot,hc⟩
    exact ⟨he,h0,h1,le_antisymm (h1 r) hroot,hc⟩
  · intro p
    exact ⟨p.hx,p.hy0,p.hy1,p.hyr.ge,p.hcut⟩

omit [DecidableEq V] in
theorem objective_ext (c : E → ℚ) (π : V → ℚ) (x : E → ℝ) (y : V → ℝ) :
    Safe (Sum.elim x y) (realLP c π y x) (fun z t => lp c π (visits z) (edges z) ≤ t) := by
  refine Safe.row ⟨Sum.elim (fun e => -c e) π,1,-∑ v, π v⟩ (fun z t => ?_) ?_
  · rw [eval,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib,one_mul]
    have pen : (∑ v, (1 - visits z v) * π v) = ∑ v, π v - ∑ v, π v * z (.inr v) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro v _
      unfold visits
      ring
    rw [lp,pen]
    unfold cost edges
    constructor <;> intro h <;> linarith
  · rw [evalExt,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Rat.cast_neg,Rat.cast_one,Rat.cast_sum,neg_mul,
      sum_neg_distrib,one_mul,realLP]
    have pen : (∑ v, (1 - y v) * (π v : ℝ)) =
        ∑ v, (π v : ℝ) - ∑ v, (π v : ℝ) * y v := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro v _
      ring
    rw [pen]
    linarith

end LP

/-- Rational input data give a rational optimizer that is optimal even
against all real feasible solutions. -/
theorem lp_real_min (g : Graph V E) (r : V) {c : E → ℚ} {π : V → ℚ}
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ x y, Feasible g r x y ∧
      ∀ x' y', RealFeasible g r x' y' → (lp c π y x : ℝ) ≤ realLP c π y' x' := by
  obtain ⟨x,y,hf,hmin⟩ := lp_min g r hc hp
  refine ⟨x,y,hf,?_⟩
  intro x' y' hp'
  have he := (LP.feasible_ext hp').conj (LP.objective_ext c π x' y')
  refine he.transfer ⟨lp c π y x,LP.combine x y,hf,le_rfl⟩ ?_
  rintro t ⟨z,hz,ht⟩
  exact (hmin _ _ hz).trans ht

end PCTSP.Model
