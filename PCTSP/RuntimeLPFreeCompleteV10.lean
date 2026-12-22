module

public import PCTSP.RuntimeLPFreeObjectiveV10
public import PCTSP.RuntimeMetricOutputCompleteV10

@[expose] public section

/-! Composition of the exact discounted epigraph interface and the
ordinary positive-metric interface with all native PCTSP computation. -/
namespace PCTSP.RuntimeLPFree
open Turing.MultiTapeTM Model Transfer
set_option maxHeartbeats 1500000

/-- Exact LP-free strict transfer, with only the exact rational epigraph
optimizer and ordinary positive-metric rounding as external subroutines.
Both correctness and polynomial runtime refer to the same executable
raw function. -/
theorem uniform_epigraph_strict_from_ordinary
    {solver : RuntimeDiscountedOptimize.Solver}
    (hs : RuntimeDiscountedOptimize.SolverCorrect solver)
    (ht : ComputableInPolyTime solver RuntimeDirection.paramsEnc RuntimeDiscountedOptimize.answerEnc)
    {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    {ordinary : RuntimeMetricOutput.OrdinarySolver}
    (ho : RuntimeMetricOutput.OrdinaryCorrect ε ordinary)
    (hot : ComputableInPolyTime ordinary RuntimeMetricOutput.metricTapeEnc RuntimeMetricOutput.cityEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime
        (strictRun (RuntimeDiscountedOptimize.optimize K solver) (ε/2)
          (RuntimeMetricOutput.metricBranch ordinary)) inputEnc outputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h
          (strictRun (RuntimeDiscountedOptimize.optimize K solver) (ε/2)
            (RuntimeMetricOutput.metricBranch ordinary) p) (3/2-ε^3/16) := by
  obtain ⟨K,_⟩ := RuntimePipeline.uniform_time
  have he : 2*(ε/2) = ε := by ring
  have hm : RuntimeStrictBudget.MetricCorrect (2*(ε/2)) (RuntimeMetricOutput.metricBranch ordinary) :=
    he.symm ▸ RuntimeMetricOutput.metricBranch_correct ho hε'
  obtain ⟨hK,hc⟩ := uniform_strict (RuntimeDiscountedOptimize.optimize_correct K hs)
    (RuntimeDiscountedOptimize.optimize_time K ht) (η := ε/2) (by linarith) (by linarith)
    hm (RuntimeMetricOutput.metricBranch_time hot)
  exact ⟨K,hK,fun p h conn => by simpa [he] using hc p h conn⟩

/-- The precise numerical improvement in the manuscript for the
exact-discounted implementation, conditional on just the two
external subroutine contracts (and their bit-time certificates). -/
theorem uniform_epigraph_strict_at_kko_from_ordinary
    {solver : RuntimeDiscountedOptimize.Solver}
    (hs : RuntimeDiscountedOptimize.SolverCorrect solver)
    (ht : ComputableInPolyTime solver RuntimeDirection.paramsEnc RuntimeDiscountedOptimize.answerEnc)
    {ordinary : RuntimeMetricOutput.OrdinarySolver}
    (ho : RuntimeMetricOutput.OrdinaryCorrect kko ordinary)
    (hot : ComputableInPolyTime ordinary RuntimeMetricOutput.metricTapeEnc RuntimeMetricOutput.cityEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime
        (strictRun (RuntimeDiscountedOptimize.optimize K solver) (kko/2)
          (RuntimeMetricOutput.metricBranch ordinary)) inputEnc outputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h
          (strictRun (RuntimeDiscountedOptimize.optimize K solver) (kko/2)
            (RuntimeMetricOutput.metricBranch ordinary) p) (3/2-(1/10^108)/16) :=
  uniform_epigraph_strict_at_kko hs ht
    (RuntimeMetricOutput.metricBranch_correct ho kko_range)
    (RuntimeMetricOutput.metricBranch_time hot)

#print axioms uniform_epigraph_strict_from_ordinary
#print axioms uniform_epigraph_strict_at_kko_from_ordinary
end PCTSP.RuntimeLPFree
