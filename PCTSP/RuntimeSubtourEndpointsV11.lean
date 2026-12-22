module

public import PCTSP.RuntimeSubtourRoundV11
public import PCTSP.RuntimeMainOracleV10

@[expose] public section

/-! Strict endpoints with native exact subtour-LP optimization.
Only the strict ordinary-metric rounding stage (and the separately stated
general separation-to-optimization premise for the exact-discounted
implementation) remains external. -/
namespace PCTSP.RuntimeSubtour
open Turing.MultiTapeTM Model Transfer
open RuntimeLPFree (run strictRun)
open RuntimeDiscountedOptimize (optimize)
open RuntimeMetricOutput (metricBranch)

theorem strict_at_kko_from_rounder {rounder : Rounder}
    (ho : GivenOptimalCorrect kko rounder)
    (ht : ComputableInPolyTime rounder givenInputEnc RuntimeMetricOutput.cityEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime (RuntimeStrictBudget.runWithMetric K (kko/2) (metricBranch (withLP rounder)))
        RuntimeInputV9.inputEnc RuntimePipeline.outputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h
          (RuntimeStrictBudget.runWithMetric K (kko/2) (metricBranch (withLP rounder)) p)
          (3/2-(1/10^108)/16) :=
  RuntimeMetricOutput.uniform_strict_at_kko_from_ordinary
    (withLP_correct ho (by have := kko_range; linarith)) (withLP_time ht)

theorem mixed_at_kko_from_rounder {rounder : Rounder}
    (ho : GivenOptimalCorrect kko rounder)
    (ht : ComputableInPolyTime rounder givenInputEnc RuntimeMetricOutput.cityEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime
        (RuntimeMixed.runWith RuntimeMixed.kkoChain (RuntimeStrictBudget.runWithMetric K (kko/2)
          (metricBranch (withLP rounder)))) RuntimeMixed.inputEnc RuntimeMixed.outputEnc ∧
      ∀ p (h : RuntimeMixed.InputValid p), Connected (RuntimeInputV9.typedGraph p.1 h.base) →
        RuntimeMixed.Correct p h
          (RuntimeMixed.runWith RuntimeMixed.kkoChain (RuntimeStrictBudget.runWithMetric K (kko/2)
            (metricBranch (withLP rounder))) p)
          (3/2-(1/10^108)/24) :=
  RuntimeMixed.uniform_kko_from_ordinary
    (withLP_correct ho (by have := kko_range; linarith)) (withLP_time ht)

theorem exact_strict_at_kko_from_rounder (h : RuntimeOracleLP.ExactSeparationOptimization)
    {rounder : Rounder}
    (ho : GivenOptimalCorrect kko rounder)
    (ht : ComputableInPolyTime rounder givenInputEnc RuntimeMetricOutput.cityEnc) :
    ∃ (opt : RuntimeDiscountedOptimize.Solver) (K : RuntimeJoinInput.KBound),
      ComputableInPolyTime (strictRun (optimize K opt) (kko/2) (metricBranch (withLP rounder)))
        RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp
          (strictRun (optimize K opt) (kko/2) (metricBranch (withLP rounder)) p)
          (3/2-(1/10^108)/16) :=
  RuntimeMainOracle.exact_strict_at_kko h
    (withLP_correct ho (by have := kko_range; linarith)) (withLP_time ht)

theorem exact_mixed_at_kko_from_rounder (h : RuntimeOracleLP.ExactSeparationOptimization)
    {rounder : Rounder}
    (ho : GivenOptimalCorrect kko rounder)
    (ht : ComputableInPolyTime rounder givenInputEnc RuntimeMetricOutput.cityEnc) :
    ∃ (opt : RuntimeDiscountedOptimize.Solver) (K : RuntimeJoinInput.KBound),
      ComputableInPolyTime (RuntimeMixed.runWith RuntimeMixed.kkoChain
        (strictRun (optimize K opt) (kko/2) (metricBranch (withLP rounder))))
        RuntimeMixed.inputEnc RuntimeMixed.outputEnc ∧
      ∀ p (hp : RuntimeMixed.InputValid p), Connected (RuntimeInputV9.typedGraph p.1 hp.base) →
        RuntimeMixed.Correct p hp (RuntimeMixed.runWith RuntimeMixed.kkoChain
          (strictRun (optimize K opt) (kko/2) (metricBranch (withLP rounder))) p)
          (3/2-(1/10^108)/24) :=
  RuntimeMainOracle.exact_mixed_at_kko h
    (withLP_correct ho (by have := kko_range; linarith)) (withLP_time ht)

#print axioms strict_at_kko_from_rounder
#print axioms mixed_at_kko_from_rounder
#print axioms exact_strict_at_kko_from_rounder
#print axioms exact_mixed_at_kko_from_rounder
end PCTSP.RuntimeSubtour
