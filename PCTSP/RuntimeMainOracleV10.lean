module

public import PCTSP.RuntimeDiscountedStandaloneV10
public import PCTSP.RuntimeDiscountedRoundV10
public import PCTSP.RuntimeMixedCompleteV10
public import PCTSP.RuntimeStrongV10

@[expose] public section

/-! Manuscript endpoints with general separation-to-optimization, not a
PCTSP-specific optimizer, as their explicit external premise. -/
namespace PCTSP.RuntimeMainOracle
open Turing.MultiTapeTM Model Transfer
open RuntimeLPFree (run strictRun)
open RuntimeDiscountedOptimize (optimize)
open RuntimeMetricOutput (metricBranch)

theorem exact_three_halves (h : RuntimeOracleLP.ExactSeparationOptimization) :
    ∃ (opt : RuntimeDiscountedOptimize.Solver) (K : RuntimeJoinInput.KBound),
      ComputableInPolyTime (run (optimize K opt)) RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (run (optimize K opt) p) (3/2) := by
  obtain ⟨opt,ht,hc⟩ := RuntimeDiscountedOptimize.exists_solver_from_oracle h
  obtain ⟨K,hK,hs⟩ := RuntimeLPFree.uniform_epigraph_three_halves hc ht
  exact ⟨opt,K,hK,hs⟩

theorem exact_strict_at_kko (h : RuntimeOracleLP.ExactSeparationOptimization)
    {ordinary : RuntimeMetricOutput.OrdinarySolver}
    (ho : RuntimeMetricOutput.OrdinaryCorrect kko ordinary)
    (ht : ComputableInPolyTime ordinary RuntimeMetricOutput.metricTapeEnc RuntimeMetricOutput.cityEnc) :
    ∃ (opt : RuntimeDiscountedOptimize.Solver) (K : RuntimeJoinInput.KBound),
      ComputableInPolyTime (strictRun (optimize K opt) (kko/2) (metricBranch ordinary))
        RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (strictRun (optimize K opt) (kko/2) (metricBranch ordinary) p)
          (3/2-(1/10^108)/16) := by
  obtain ⟨opt,topt,hopt⟩ := RuntimeDiscountedOptimize.exists_solver_from_oracle h
  obtain ⟨K,hK,hS⟩ := RuntimeLPFree.uniform_epigraph_strict_at_kko_from_ordinary hopt topt ho ht
  exact ⟨opt,K,hK,hS⟩

theorem exact_mixed_at_kko (h : RuntimeOracleLP.ExactSeparationOptimization)
    {ordinary : RuntimeMetricOutput.OrdinarySolver}
    (ho : RuntimeMetricOutput.OrdinaryCorrect kko ordinary)
    (ht : ComputableInPolyTime ordinary RuntimeMetricOutput.metricTapeEnc RuntimeMetricOutput.cityEnc) :
    ∃ (opt : RuntimeDiscountedOptimize.Solver) (K : RuntimeJoinInput.KBound),
      ComputableInPolyTime (RuntimeMixed.runWith RuntimeMixed.kkoChain
        (strictRun (optimize K opt) (kko/2) (metricBranch ordinary)))
        RuntimeMixed.inputEnc RuntimeMixed.outputEnc ∧
      ∀ p (hp : RuntimeMixed.InputValid p), Connected (RuntimeInputV9.typedGraph p.1 hp.base) →
        RuntimeMixed.Correct p hp (RuntimeMixed.runWith RuntimeMixed.kkoChain
          (strictRun (optimize K opt) (kko/2) (metricBranch ordinary)) p)
          (3/2-(1/10^108)/24) := by
  obtain ⟨opt,topt,hopt⟩ := RuntimeDiscountedOptimize.exists_solver_from_oracle h
  obtain ⟨K,hK,hS⟩ := RuntimeMixed.uniform_exact_kko_from_ordinary hopt topt ho ht
  exact ⟨opt,K,hK,hS⟩

theorem compressed_three_halves (h : RuntimeOracleLP.ExactSeparationOptimization)
    {F : RuntimeStrong.FTInput → RuntimeStrong.Weights} (hc : RuntimeStrong.FTCorrect F)
    (ht : ComputableInPolyTime F RuntimeStrong.ftInputEnc RuntimeStrong.weightsEnc) :
    ∃ (opt : RuntimeDiscountedOptimize.Solver) (K : RuntimeJoinInput.KBound),
      ComputableInPolyTime (run (RuntimeStrong.run (RuntimeStrong.reduce F) (optimize K opt)))
        RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp
          (run (RuntimeStrong.run (RuntimeStrong.reduce F) (optimize K opt)) p) (3/2) := by
  obtain ⟨opt,topt,hopt⟩ := RuntimeDiscountedOptimize.exists_solver_from_oracle h
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  exact ⟨opt,K,RuntimeStrong.uniform_lpFree hc ht (RuntimeDiscountedOptimize.optimize_correct K hopt)
    (RuntimeDiscountedOptimize.optimize_time K topt)⟩

#print axioms exact_three_halves
#print axioms exact_strict_at_kko
#print axioms exact_mixed_at_kko
#print axioms compressed_three_halves
end PCTSP.RuntimeMainOracle
