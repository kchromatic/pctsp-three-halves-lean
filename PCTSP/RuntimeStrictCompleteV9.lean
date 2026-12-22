module

public import PCTSP.RuntimeStrictSpecV9
public import PCTSP.RuntimePipelineCorrectV9

@[expose] public section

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
variable {x : Fin (RuntimeInputV9.m p) → ℚ} {y : Fin (RuntimeInputV9.n p) → ℚ}

/-- The native strict-budget candidate is certified from actual growth,
supplement, discounted-join interpolation and Eulerian output. -/
theorem first_branch_spec (K : RuntimeJoinInput.KBound) {η : ℚ} (hη : 0 ≤ η)
    (conn : Connected g) (f : Feasible g r x y)
    (hLP : RuntimeInputV9.solveLP p = (true,(List.ofFn x,List.ofFn y))) :
    ∃ W n route, RouteOutput p h (run K η p) W n route ∧
      value c π W n ≤ 3/2*(cost c x+penalty y π)-η/(1+η)*lowPenalty η y π := by
  have hp := RuntimeInputV9.typedPrize_nonneg p h
  obtain ⟨L,T,B,tree,q,d,u,hd,hraw,hregions,hreg,hfrozen,hparts,hu,ho,h₁⟩ :=
    RuntimePreprocess.prepare_correct_typed_aux p h conn f (budget_nonneg hη y π hp)
  let regions := RuntimePreprocess.activeList q.u.run q.rs
  let frozen := RuntimePreprocess.frozenList q.u.run q.rs
  let parts := RuntimePreprocess.partsList q.u.run q.rs
  let log := q.ls.map (RuntimeScan.packMerge v k)
  have hscan := RuntimePreprocess.second_scan g v k («r» := r) (B := B) q d hd
  obtain ⟨a,route,hout,hvalid,hclosed,hvis,hcounts,_,hA⟩ :=
    RuntimePipeline.finish_prepared g v k K tree d regions frozen parts log hregions hreg hfrozen hparts hscan f hu ho h₁
  refine ⟨a.W,a.output,route,⟨?_,hvalid,hclosed,hvis,hcounts⟩,hA.trans ?_⟩
  · rw [run,RuntimePipeline.runWith,preprocess_pack p h η hLP,hraw]
    exact hout
  · rw [mul_add,add_sub_assoc]
    exact add_le_add le_rfl (first_estimate hη y π a.K f.hy1 hp)

/-- Complete native PCTSP-specific strict transfer conditional on the
graph-lifted metric rounding contract. All LP and first-candidate data
are computed by the native implementation. -/
theorem runWithMetric_point (K : RuntimeJoinInput.KBound) {η : ℚ} (hη : 0 < η) (hη' : η < 1)
    {metric : MetricInput → Output} (hm : MetricCorrect (2*η) metric)
    (conn : Connected g) (f : Feasible g r x y)
    (hLP : RuntimeInputV9.solveLP p = (true,(List.ofFn x,List.ofFn y))) :
    ∃ W n route, RouteOutput p h (runWithMetric K η metric p) W n route ∧
      Walk g r r W n ∧ value c π W n ≤ (3/2-(2*η)^3/16)*lp c π y x := by
  obtain ⟨WA,nA,routeA,hA,hvalA⟩ := first_branch_spec p h K hη.le conn f hLP
  obtain ⟨WB,nB,routeB,hB,hvalB⟩ := metric_branch_spec p h hη hη' hm conn f hLP
  exact choose_route_spec p h hη hη' f hA hB hvalA hvalB

/-- The strict factor compares the actual chosen route against every real
LP point and every feasible rooted closed walk, using the same final
specification as the unconditional three-halves pipeline. -/
theorem runWithMetric_spec (K : RuntimeJoinInput.KBound) {η : ℚ} (hη : 0 < η) (hη' : η < 1)
    {metric : MetricInput → Output} (hm : MetricCorrect (2*η) metric) (conn : Connected g) :
    RuntimePipeline.Correct p h (runWithMetric K η metric p) (3/2-(2*η)^3/16) := by
  obtain ⟨x,y,hLP,f,hmin⟩ := RuntimeInputV9.solveLP_spec p h
  obtain ⟨W,n,route,hr,_,hb⟩ := runWithMetric_point p h K hη hη' hm conn f hLP
  have hnn : 0 ≤ (3/2-(2*η)^3/16) := by
    have hu := pow_le_pow_left₀ (show (0:ℚ) ≤ 2*η by positivity)
      (show 2*η ≤ 2 by linarith) 3
    linarith
  exact RuntimePipeline.correct_of_optimal p h hnn hmin hr hb

open Turing.MultiTapeTM in
/-- Uniform bit-time strict certificate conditional on the supplied
metric branch's native graph-lifted contract and certified polynomial
runtime. This theorem does not discharge either of those metric premises. -/
theorem uniform_strict {η : ℚ} (hη : 0 < η) (hη' : η < 1)
    {metric : MetricInput → Output} (hm : MetricCorrect (2*η) metric)
    (ht : ComputableInPolyTime metric metricEnc outputEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime (runWithMetric K η metric) inputEnc outputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h (runWithMetric K η metric p) (3/2-(2*η)^3/16) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  exact ⟨K,runWithMetric_time K η ht,fun p h => runWithMetric_spec p h K hη hη' hm⟩

#print axioms first_branch_spec
#print axioms runWithMetric_point
#print axioms runWithMetric_spec
#print axioms uniform_strict
end PCTSP.RuntimeStrictBudget
