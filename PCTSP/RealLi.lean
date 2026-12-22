module

public import PCTSP.Li
public import PCTSP.RealLP

@[expose] public section

/-! Common optimizer of the two metric LPs, including comparison to all
real solutions of either LP. -/
namespace PCTSP.Li
open Finset Split
variable {V : Type} [Fintype V] [DecidableEq V]
    {r : V} {q : V × V → ℚ} {y : V → ℚ}

structure RealLiFeasible (r : V) (q : V × V → ℝ) (y : V → ℝ) : Prop where
  nn : ∀ e, 0 ≤ q e
  root : y r = 1
  root_cap : (∑ e ∈ (complete V).cut {r}, q e) ≤ 2
  degree : ∀ v, v ≠ r → (∑ e ∈ (complete V).cut {v}, q e) = 2 * y v
  cuts : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ ∑ e ∈ (complete V).cut S, q e
  no_loops : ∀ v, q (v,v) = 0

theorem LiFeasible.cast (h : LiFeasible r q y) :
    RealLiFeasible r (fun e => (q e : ℝ)) (fun v => (y v : ℝ)) := by
  refine ⟨fun e => by exact_mod_cast h.nn e,by exact_mod_cast h.root,?_,?_,?_,
    fun v => by exact_mod_cast h.no_loops v⟩
  · rw [← Rat.cast_sum]
    exact_mod_cast (mass_cap q {r}).le.trans h.root_cap
  · intro v hv
    rw [← Rat.cast_sum]
    exact_mod_cast (mass_cap q {v}).trans (h.degree v hv)
  · intro S hs v hv
    rw [← Rat.cast_sum]
    exact_mod_cast (h.cuts S hs v hv).trans_eq (mass_cap q S).symm

theorem RealLiFeasible.feasible {w : V × V → ℝ} {a : V → ℝ} (h : RealLiFeasible r w a) :
    Model.RealFeasible (complete V) r w a := by
  refine ⟨h.nn,?_,?_,h.root,h.cuts⟩
  · intro v
    by_cases hr : v = r
    · rw [hr,h.root]; norm_num
    · have hnn : 0 ≤ ∑ e ∈ (complete V).cut {v}, w e := sum_nonneg (fun e _ => h.nn e)
      linarith only [hnn,h.degree v hr]
  · intro v
    by_cases hr : v = r
    · rw [hr,h.root]
    · have hcut := h.cuts ({r} : Finset V)ᶜ (by simp) v (by simp [hr])
      have eq : (complete V).cut ({r} : Finset V)ᶜ = (complete V).cut {r} := by
        ext e
        by_cases ha : e.1 = r <;> by_cases hb : e.2 = r <;> simp [Graph.cut,complete,ha,hb]
      rw [eq] at hcut
      linarith only [hcut,h.root_cap]

/-- The same rational point is optimal in both LPs even when the competing
vectors may have arbitrary real entries. -/
theorem common_real_optimum (d : V → V → ℚ) (r : V) (π : V → ℚ)
    (hm : Metric d) (hp : ∀ v, 0 ≤ π v) :
    ∃ z y, LiFeasible r z y ∧ cap z {r} = 2 * peak r y ∧
      ∀ w h, Model.RealFeasible (complete V) r w h ∨ RealLiFeasible r w h →
        Model.realLP (lengths d) π (fun v => (y v : ℝ)) (fun e => (z e : ℝ)) ≤
          Model.realLP (lengths d) π h w := by
  obtain ⟨x,y,hf,hmin⟩ :=
    Model.lp_real_min (complete V) r (c := lengths d) (fun _ => hm.nonneg _ _) hp
  obtain ⟨z,hz,he,hc⟩ := parsimony hm hf
  refine ⟨z,y,hz,he,?_⟩
  intro w h hw
  have cmp : Model.lp (lengths d) π y z ≤ Model.lp (lengths d) π y x := by
    simp only [Model.lp,cost_length]
    exact add_le_add hc le_rfl
  have heq : Model.realLP (lengths d) π (fun v => (y v : ℝ)) (fun e => (z e : ℝ)) =
      (Model.lp (lengths d) π y z : ℝ) := by
    simp [Model.realLP,Model.lp,cost]
  rw [heq]
  exact (Rat.cast_le.mpr cmp).trans (hmin _ _ (hw.elim id RealLiFeasible.feasible))

end PCTSP.Li
