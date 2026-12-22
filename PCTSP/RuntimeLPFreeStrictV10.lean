module

public import PCTSP.RuntimeLPFreeSpecV10
public import PCTSP.RuntimeStrictKKOV9

@[expose] public section

/-! Algorithm 1 with alternative first budgets in the strict transfer.
The rooted LP is solved solely to obtain the budget vector and the input
of the metric branch; the parity-correction optimizer itself receives
no initial LP point and is the same optimizer as in the main algorithm. -/
namespace PCTSP.RuntimeLPFree
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model Model.PointwiseV7 RuntimeGraphOps Transfer TwoBudgets
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

abbrev MetricInput := RuntimeStrictBudget.MetricInput
abbrev metricEnc := RuntimeStrictBudget.metricEnc

def strictBudgeted (η : ℚ) (p : Input) : Budgeted :=
  (p,RuntimeStrictBudget.budgetTape η (RuntimeInputV9.prizes p) (RuntimeInputV9.solveLP p).2.2)

theorem strictBudgeted_time (η : ℚ) : ComputableInPolyTime (strictBudgeted η) inputEnc budgetedEnc :=
  id'.prod ((RuntimeStrictBudget.budgetTape_time η).comp (RuntimeInputV9.prizes_time.prod
    RuntimeInputV9.solveLP_time.snd'.snd'))

def strictFirst (opt : Optimizer) (η : ℚ) (p : Input) : Output :=
  runBudgeted opt (strictBudgeted η p)

theorem strictFirst_time {opt : Optimizer} (η : ℚ)
    (ht : ComputableInPolyTime opt RuntimeDirection.paramsEnc joinEnc) :
    ComputableInPolyTime (strictFirst opt η) inputEnc outputEnc :=
  (runBudgeted_time ht).comp (strictBudgeted_time η)

def strictRun (opt : Optimizer) (η : ℚ) (metric : MetricInput → Output) (p : Input) : Output :=
  RuntimeStrictBudget.choose p (strictFirst opt η p) (metric (RuntimeStrictBudget.metricTape η p))

theorem strictRun_time {opt : Optimizer} (η : ℚ) {metric : MetricInput → Output}
    (ht : ComputableInPolyTime opt RuntimeDirection.paramsEnc joinEnc)
    (hm : ComputableInPolyTime metric metricEnc outputEnc) :
    ComputableInPolyTime (strictRun opt η metric) inputEnc outputEnc :=
  RuntimeStrictBudget.chooseWith_time (a := strictFirst opt η)
    (b := metric ∘ RuntimeStrictBudget.metricTape η) (strictFirst_time η ht)
    (hm.comp (RuntimeStrictBudget.metricTape_time η))

variable (p : Input) (h : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "c" => RuntimeInputV9.typedCost p
local notation "π" => RuntimeInputV9.typedPrize p
local notation "v" => Equiv.refl V
local notation "k" => Equiv.refl E

theorem strictFirst_spec {opt : Optimizer} (hc : OptimizerCorrect opt)
    {η : ℚ} (hη : 0 ≤ η) (conn : Connected g)
    {x : E → ℚ} {y : V → ℚ} (fxy : Feasible g r x y)
    (hLP : RuntimeInputV9.solveLP p = (true,(List.ofFn x,List.ofFn y))) :
    ∃ W n route, RuntimeStrictBudget.RouteOutput p h (strictFirst opt η p) W n route ∧
      value c π W n ≤ 3/2*(cost c x+penalty y π)-η/(1+η)*lowPenalty η y π := by
  have hp := RuntimeInputV9.typedPrize_nonneg p h
  have hβ := budget_nonneg hη y π hp
  obtain ⟨a,route,hout,_,hb⟩ := runBudgeted_point p h hc conn fxy hβ
  have hraw : strictBudgeted η p = (p,List.ofFn (budget η y π)) := by
    unfold strictBudgeted
    rw [hLP,RuntimeInputV9.prizes_eq p h]
    change (p,RuntimeStrictBudget.budgetTape η (values v π) (values v y)) = _
    rw [RuntimeStrictBudget.budgetTape_spec]
    rfl
  refine ⟨a.W,a.output,route,?_,hb.trans ?_⟩
  · rwa [strictFirst,hraw]
  · rw [mul_add,add_sub_assoc]
    exact add_le_add le_rfl (first_estimate hη y π a.K fxy.hy1 hp)

theorem strictRun_point {opt : Optimizer} (hc : OptimizerCorrect opt)
    {η : ℚ} (hη : 0 < η) (hη' : η < 1)
    {metric : MetricInput → Output} (hm : RuntimeStrictBudget.MetricCorrect (2*η) metric)
    (conn : Connected g) {x : E → ℚ} {y : V → ℚ} (fxy : Feasible g r x y)
    (hLP : RuntimeInputV9.solveLP p = (true,(List.ofFn x,List.ofFn y))) :
    ∃ W n route, RuntimeStrictBudget.RouteOutput p h (strictRun opt η metric p) W n route ∧
      Walk g r r W n ∧ value c π W n ≤ (3/2-(2*η)^3/16)*lp c π y x := by
  obtain ⟨WA,nA,routeA,hA,hvalA⟩ := strictFirst_spec p h hc hη.le conn fxy hLP
  obtain ⟨WB,nB,routeB,hB,hvalB⟩ := RuntimeStrictBudget.metric_branch_spec p h hη hη' hm conn fxy hLP
  exact RuntimeStrictBudget.choose_route_spec p h hη hη' fxy hA hB hvalA hvalB

theorem strictRun_spec {opt : Optimizer} (hc : OptimizerCorrect opt)
    {η : ℚ} (hη : 0 < η) (hη' : η < 1)
    {metric : MetricInput → Output} (hm : RuntimeStrictBudget.MetricCorrect (2*η) metric)
    (conn : Connected g) : RuntimePipeline.Correct p h (strictRun opt η metric p) (3/2-(2*η)^3/16) := by
  obtain ⟨x,y,hLP,f,hmin⟩ := RuntimeInputV9.solveLP_spec p h
  obtain ⟨W,n,route,hr,_,hb⟩ := strictRun_point p h hc hη hη' hm conn f hLP
  have hrho : 0 ≤ (3/2-(2*η)^3/16) := by
    have hu := pow_le_pow_left₀ (show (0:ℚ) ≤ 2*η by positivity)
      (show 2*η ≤ 2 by linarith) 3
    linarith
  exact RuntimePipeline.correct_of_optimal p h hrho hmin hr hb

theorem uniform_strict {opt : Optimizer} (hc : OptimizerCorrect opt)
    (ht : ComputableInPolyTime opt RuntimeDirection.paramsEnc joinEnc)
    {η : ℚ} (hη : 0 < η) (hη' : η < 1)
    {metric : MetricInput → Output} (hm : RuntimeStrictBudget.MetricCorrect (2*η) metric)
    (hmt : ComputableInPolyTime metric metricEnc outputEnc) :
    ComputableInPolyTime (strictRun opt η metric) inputEnc outputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h (strictRun opt η metric p) (3/2-(2*η)^3/16) :=
  ⟨strictRun_time η ht hmt,fun p h => strictRun_spec p h hc hη hη' hm⟩

#print axioms strictFirst_spec
#print axioms uniform_strict
end PCTSP.RuntimeLPFree
