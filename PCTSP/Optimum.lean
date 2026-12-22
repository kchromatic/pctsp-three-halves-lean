module

public import PCTSP.Eliminate
public import PCTSP.Model
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! The minimum of the rational rooted cut relaxation is attained. -/
namespace PCTSP.Model
open Finset Eliminate
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {g : Graph V E} {r : V} {c : E → ℚ} {π : V → ℚ}

namespace LP
abbrev Point (V E : Type) := E ⊕ V → ℚ
def edges (x : Point V E) (e : E) := x (.inl e)
def visits (x : Point V E) (v : V) := x (.inr v)
def combine (x : E → ℚ) (y : V → ℚ) : Point V E := Sum.elim x y

private theorem coord {I : Type} [Fintype I] (j : I) (a b : ℚ) :
    Poly (fun (x : I → ℚ) _ => 0 ≤ a * x j + b) := by
  classical
  refine Poly.row ⟨fun i => if i = j then a else 0,0,b⟩ (fun x t => ?_)
  simp [eval,ite_mul]

private theorem cut (g : Graph V E) (S : Finset V) (v : V) :
    Poly (fun (x : Point V E) _ => 2 * visits x v ≤ mass (edges x) (g.cut S)) := by
  classical
  refine Poly.row ⟨Sum.elim (fun e => if e ∈ g.cut S then 1 else 0)
    (fun w => if w = v then -2 else 0),0,0⟩ (fun x t => ?_)
  rw [eval,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',
    mem_univ,ite_true,add_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  unfold mass edges visits
  constructor <;> intro h <;> linarith

theorem feasible (g : Graph V E) (r : V) :
    Poly (fun (x : Point V E) _ => Feasible g r (edges x) (visits x)) := by
  have hx : Poly (fun (x : Point V E) _ => ∀ e, 0 ≤ edges x e) := by
    apply Poly.all
    intro e
    simpa [edges] using coord (I := E ⊕ V) (.inl e) 1 0
  have hy : Poly (fun (x : Point V E) _ => ∀ v, 0 ≤ visits x v) := by
    apply Poly.all
    intro v
    simpa [visits] using coord (I := E ⊕ V) (.inr v) 1 0
  have hy' : Poly (fun (x : Point V E) _ => ∀ v, visits x v ≤ 1) := by
    apply Poly.all
    intro v
    apply (coord (I := E ⊕ V) (.inr v) (-1) 1).congr
    intro x t
    unfold visits
    constructor <;> intro h <;> linarith
  have hr : Poly (fun (x : Point V E) _ => 1 ≤ visits x r) := by
    apply (coord (I := E ⊕ V) (.inr r) 1 (-1)).congr
    intro x t
    unfold visits
    constructor <;> intro h <;> linarith
  have hc : Poly (fun (x : Point V E) _ =>
      ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * visits x v ≤ mass (edges x) (g.cut S)) := by
    apply Poly.all
    intro S
    apply Poly.imp
    apply Poly.all
    intro v
    exact (cut g S v).imp
  apply (hx.conj (hy.conj (hy'.conj (hr.conj hc)))).congr
  intro x t
  constructor
  · rintro ⟨he,h0,h1,hroot,hc⟩
    exact ⟨he,h0,h1,le_antisymm (h1 r) hroot,hc⟩
  · intro h
    exact ⟨h.hx,h.hy0,h.hy1,h.hyr.ge,h.hcut⟩

omit [DecidableEq V] in
theorem objective (c : E → ℚ) (π : V → ℚ) :
    Poly (fun (x : Point V E) t => lp c π (visits x) (edges x) ≤ t) := by
  refine Poly.row ⟨Sum.elim (fun e => -c e) π,1,-∑ v, π v⟩ (fun x t => ?_)
  rw [eval,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib,one_mul]
  have pen : (∑ v, (1 - visits x v) * π v) = ∑ v, π v - ∑ v, π v * x (.inr v) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    unfold visits
    ring
  rw [lp,pen]
  unfold cost edges
  constructor <;> intro h <;> linarith

end LP

/-- Minimize the rooted cut relaxation. The rational epigraph is nonempty
(the root alone) and bounded from below by zero. -/
theorem lp_min (g : Graph V E) (r : V) {c : E → ℚ} {π : V → ℚ}
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ x y, Feasible g r x y ∧
      ∀ x' y', Feasible g r x' y' → lp c π y x ≤ lp c π y' x' := by
  let ep := fun (x : LP.Point V E) t =>
    Feasible g r (LP.edges x) (LP.visits x) ∧ lp c π (LP.visits x) (LP.edges x) ≤ t
  have he : Poly ep := (LP.feasible g r).conj (LP.objective c π)
  have init : ∃ t x, ep x t := by
    let x := fun _ : E => (0 : ℚ)
    let y := fun v : V => if v = r then (1 : ℚ) else 0
    have hf : Feasible g r x y := by
      refine ⟨fun _ => le_rfl, ?_, ?_, by simp [y], ?_⟩
      · intro v
        unfold y
        split_ifs <;> norm_num
      · intro v
        unfold y
        split_ifs <;> norm_num
      · intro S hs v hv
        have hn : v ≠ r := fun h => hs (h ▸ hv)
        simp [y,hn,x,mass]
    exact ⟨lp c π y x,LP.combine x y,hf,le_rfl⟩
  have hb : ∃ z, ∀ t, (∃ x, ep x t) → z ≤ t := by
    refine ⟨0,?_⟩
    rintro t ⟨x,hf,ht⟩
    apply le_trans _ ht
    apply add_nonneg
    · exact sum_nonneg fun e _ => mul_nonneg (hc e) (hf.hx e)
    · exact sum_nonneg fun v _ => mul_nonneg (sub_nonneg.mpr (hf.hy1 v)) (hp v)
  obtain ⟨t,⟨x,hf,ht⟩,hmin⟩ := he.min init hb
  exact ⟨LP.edges x,LP.visits x,hf,fun x' y' hf' =>
    ht.trans (hmin _ ⟨LP.combine x' y',hf',le_rfl⟩)⟩

end PCTSP.Model
