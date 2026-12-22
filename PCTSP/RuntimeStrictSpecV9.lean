module

public import PCTSP.RuntimeStrictSelectV9
public import PCTSP.RuntimePipelineSpecV9
public import PCTSP.NativeAssemblyV8

@[expose] public section

/-! The strict PCTSP-specific transfer acts on the two actual native
candidate tapes. The strengthened ordinary metric rounder, including its
lift from the metric closure, is an explicit supplied algorithm and
correctness contract, not an implementation in this module. -/
namespace PCTSP.RuntimeStrictBudget
open Finset Model Model.PointwiseV7 WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps Transfer TwoBudgets
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable (p : Input) (h : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "c" => RuntimeInputV9.typedCost p
local notation "π" => RuntimeInputV9.typedPrize p
local notation "v" => Equiv.refl V
local notation "k" => Equiv.refl E

/-- All claimed data agree with the actual successful output encoding. -/
def RouteOutput (q : Output) (W : Finset V) (n : E → ℕ)
    (route : ExecutableEulerV8.Route V E) : Prop :=
  q = (true,(mask v W,(RuntimeEuler.packN k n,RuntimeEuler.packRoute v k route))) ∧
  ExecutableEulerV8.Valid g r route ∧ ExecutableEulerV8.finish r route = r ∧
  ExecutableEulerV8.visits r route = W ∧ ExecutableEulerV8.counts route = n

theorem RouteOutput.walk {q : Output} {W : Finset V} {n : E → ℕ}
    {route : ExecutableEulerV8.Route V E} (hr : RouteOutput p h q W n route) :
    Walk g r r W n := by
  obtain ⟨_,hv,hclosed,hvis,hcounts⟩ := hr
  have hw := ExecutableEulerV8.toWalk r route hv
  rwa [hclosed,hvis,hcounts] at hw

theorem RouteOutput.ok {q : Output} {W : Finset V} {n : E → ℕ}
    {route : ExecutableEulerV8.Route V E} (hr : RouteOutput p h q W n route) :
    q.1 = true := congrArg Prod.fst hr.1

theorem RouteOutput.obj_eq {q : Output} {W : Finset V} {n : E → ℕ}
    {route : ExecutableEulerV8.Route V E} (hr : RouteOutput p h q W n route) :
    obj p q = value c π W n := by
  rw [hr.1]
  exact obj_spec v k p c π W n _ (RuntimeInputV9.costs_eq p h) (RuntimeInputV9.prizes_eq p h) rfl true

/-- Contract of a supplied strengthened metric branch on a labelled graph.
It covers the specified high vertices, possibly using other Steiner
vertices, and its route cost satisfies the strengthened fractional-cut
bound. This explicitly includes the reduction/lift from the ordinary
metric-TSP result; the ordinary solver is not constructed here. -/
def MetricCorrect (ε : ℚ) (metric : MetricInput → Output) : Prop :=
  ∀ (p : Input) (h : RuntimeInputV9.Valid p)
    (H : Finset (Fin (RuntimeInputV9.n p))) (z : Fin (RuntimeInputV9.m p) → ℚ),
    Connected (RuntimeInputV9.typedGraph p h) →
    RuntimeInputV9.typedRoot p h ∈ H → (∀ e, 0 ≤ z e) →
    TerminalCuts (RuntimeInputV9.typedGraph p h) H z →
    ∃ W n route,
      RouteOutput p h (metric (true,(p,(mask (Equiv.refl _) H,List.ofFn z)))) W n route ∧
      H ⊆ W ∧ cost (RuntimeInputV9.typedCost p) (counts n) ≤ (3/2-ε)*cost (RuntimeInputV9.typedCost p) z

variable {x : Fin (RuntimeInputV9.m p) → ℚ} {y : Fin (RuntimeInputV9.n p) → ℚ}

theorem metricTape_pack (η : ℚ)
    (hLP : RuntimeInputV9.solveLP p = (true,(List.ofFn x,List.ofFn y))) :
    metricTape η p = (true,(p,(mask v (high η y),List.ofFn (scale η x)))) := by
  unfold metricTape
  rw [hLP]
  change (true,(p,(highMask η (values v y),scaled η (values k x)))) = _
  rw [highMask_spec,scaled_spec]
  rfl

include h in
theorem preprocess_pack (η : ℚ)
    (hLP : RuntimeInputV9.solveLP p = (true,(List.ofFn x,List.ofFn y))) :
    preprocess η p = RuntimePreprocess.prepareWith RuntimeGrowthTape.full RuntimeSupplement.supplement
      (p,((true,(List.ofFn x,List.ofFn y)),List.ofFn (budget η y π))) := by
  unfold preprocess strictInput givenPrimal
  rw [hLP,RuntimeInputV9.prizes_eq p h]
  change RuntimePreprocess.prepareWith RuntimeGrowthTape.full RuntimeSupplement.supplement
    (p,((true,(List.ofFn x,List.ofFn y)),budgetTape η (values v π) (values v y))) = _
  rw [budgetTape_spec]
  rfl

/-- The actual metric candidate meets the second two-budget estimate. -/
theorem metric_branch_spec {η : ℚ} (hη : 0 < η) (hη' : η < 1)
    {metric : MetricInput → Output} (hm : MetricCorrect (2*η) metric)
    (conn : Connected g) (f : Feasible g r x y)
    (hLP : RuntimeInputV9.solveLP p = (true,(List.ofFn x,List.ofFn y))) :
    ∃ W n route, RouteOutput p h (metric (metricTape η p)) W n route ∧
      value c π W n ≤ (3/2-η/2)*cost c x + lowPenalty η y π/η := by
  obtain ⟨W,n,route,hr,hcover,htravel⟩ := hm p h (high η y) (scale η x) conn
    (root_high hη.le f.hyr) (scale_nonneg (sub_pos.mpr hη') f.hx)
    (high_cuts (sub_pos.mpr hη') f.hcut)
  rw [← metricTape_pack p η hLP] at hr
  have hL : 0 ≤ cost c x := sum_nonneg fun e _ =>
    mul_nonneg (RuntimeInputV9.typedCost_nonneg p h e) (f.hx e)
  rw [cost_scale] at htravel
  have hp := RuntimeInputV9.typedPrize_nonneg p h
  have hmiss : (∑ w, if w ∈ W then (0 : ℚ) else π w) ≤ missedBound η y π := by
    apply sum_le_sum
    intro w _
    by_cases hw : 1-η ≤ y w
    · rw [ite_eq_left (hcover (mem_high.mpr hw)),ite_eq_left hw]
    · rw [ite_eq_right hw]; split; exact hp w; exact le_rfl
  exact ⟨W,n,route,hr,add_le_add (htravel.trans (travel hη' hL)) (hmiss.trans (missed hη y π hp))⟩

/-- A valid route attaining the strict bound is the actual cheaper tape,
not an existentially selected mathematical walk. -/
theorem choose_route_spec {η : ℚ} (hη : 0 < η) (hη' : η < 1)
    (f : Feasible g r x y)
    {a b : Output} {WA WB : Finset V} {nA nB : E → ℕ}
    {routeA routeB : ExecutableEulerV8.Route V E}
    (ha : RouteOutput p h a WA nA routeA)
    (hb : RouteOutput p h b WB nB routeB)
    (hA : value c π WA nA ≤ 3/2*(cost c x+penalty y π)-η/(1+η)*lowPenalty η y π)
    (hB : value c π WB nB ≤ (3/2-η/2)*cost c x+lowPenalty η y π/η) :
    ∃ W n route, RouteOutput p h (choose p a b) W n route ∧
      Walk g r r W n ∧ value c π W n ≤ (3/2-(2*η)^3/16)*lp c π y x := by
  have hp := RuntimeInputV9.typedPrize_nonneg p h
  obtain ⟨hsel,hcost⟩ := choose_strict p a b hη hη' (penalty_nonneg f.hy1 hp)
    (low_le η y π f.hy1 hp) (ha.ok p h) (hb.ok p h)
    (by rw [ha.obj_eq p h]; exact hA) (by rw [hb.obj_eq p h]; exact hB)
  rcases hsel with hs|hs
  · rw [hs,ha.obj_eq p h] at hcost
    exact ⟨WA,nA,routeA,hs.symm ▸ ha,ha.walk p h,hcost⟩
  · rw [hs,hb.obj_eq p h] at hcost
    exact ⟨WB,nB,routeB,hs.symm ▸ hb,hb.walk p h,hcost⟩

#print axioms metric_branch_spec
#print axioms choose_route_spec

end PCTSP.RuntimeStrictBudget
