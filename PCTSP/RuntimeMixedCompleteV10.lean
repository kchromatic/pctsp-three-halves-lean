module

public import PCTSP.RuntimeMixedCorrectV10
public import PCTSP.RuntimeLPFreeCompleteV10

@[expose] public section

/-! The mixed-prize reduction consumes the two exact manuscript endpoints.
No graph-lifted metric assumption is needed. -/
namespace PCTSP.RuntimeMixed
open Turing.MultiTapeTM Model Transfer

theorem uniform_kko_from_ordinary
    {ordinary : RuntimeMetricOutput.OrdinarySolver}
    (ho : RuntimeMetricOutput.OrdinaryCorrect kko ordinary)
    (hot : ComputableInPolyTime ordinary RuntimeMetricOutput.metricTapeEnc RuntimeMetricOutput.cityEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime
        (runWith kkoChain (RuntimeStrictBudget.runWithMetric K (kko/2)
          (RuntimeMetricOutput.metricBranch ordinary))) inputEnc outputEnc ∧
      ∀ p (h : InputValid p), Connected (RuntimeInputV9.typedGraph p.1 h.base) →
        Correct p h
          (runWith kkoChain (RuntimeStrictBudget.runWithMetric K (kko/2)
            (RuntimeMetricOutput.metricBranch ordinary)) p)
          (3/2-(1/10^108)/24) := by
  obtain ⟨K,hK,hA⟩ := RuntimeMetricOutput.uniform_strict_at_kko_from_ordinary ho hot
  exact ⟨K,kko_mixed_transfer hK hA⟩

theorem uniform_exact_kko_from_ordinary
    {solver : RuntimeDiscountedOptimize.Solver}
    (hs : RuntimeDiscountedOptimize.SolverCorrect solver)
    (ht : ComputableInPolyTime solver RuntimeDirection.paramsEnc RuntimeDiscountedOptimize.answerEnc)
    {ordinary : RuntimeMetricOutput.OrdinarySolver}
    (ho : RuntimeMetricOutput.OrdinaryCorrect kko ordinary)
    (hot : ComputableInPolyTime ordinary RuntimeMetricOutput.metricTapeEnc RuntimeMetricOutput.cityEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime
        (runWith kkoChain (RuntimeLPFree.strictRun (RuntimeDiscountedOptimize.optimize K solver) (kko/2)
          (RuntimeMetricOutput.metricBranch ordinary))) inputEnc outputEnc ∧
      ∀ p (h : InputValid p), Connected (RuntimeInputV9.typedGraph p.1 h.base) →
        Correct p h
          (runWith kkoChain (RuntimeLPFree.strictRun (RuntimeDiscountedOptimize.optimize K solver) (kko/2)
            (RuntimeMetricOutput.metricBranch ordinary)) p)
          (3/2-(1/10^108)/24) := by
  obtain ⟨K,hK,hA⟩ := RuntimeLPFree.uniform_epigraph_strict_at_kko_from_ordinary hs ht ho hot
  exact ⟨K,kko_mixed_transfer hK hA⟩

#print axioms uniform_kko_from_ordinary
#print axioms uniform_exact_kko_from_ordinary
end PCTSP.RuntimeMixed
