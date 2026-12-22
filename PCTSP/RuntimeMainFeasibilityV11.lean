module

public import PCTSP.RuntimeOracleEpigraphV11
public import PCTSP.RuntimeMainOracleV10
public import PCTSP.RuntimeSubtourRoundV11

@[expose] public section

/-! Native optimization on the input lattice yields the manuscript's
endpoints with the strictly narrower exact-feasibility core. The generic
feasibility theorem is still an explicit premise, not a Lean axiom. -/
namespace PCTSP.RuntimeMainFeasibility
open Turing.MultiTapeTM Model Transfer
open RuntimeLPFree (run strictRun)
open RuntimeDiscountedOptimize (optimize)
open RuntimeMetricOutput (metricBranch)
set_option maxHeartbeats 1500000

theorem exact_three_halves (h : RuntimeOracleLP.ExactSeparationFeasibility) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (run opt) RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (run opt p) (3/2) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  obtain ⟨opt,hc,ht⟩ := RuntimeDiscountedOptimize.exists_lp_free_optimizer_from_feasibility K h
  exact ⟨opt,RuntimeLPFree.uniform_three_halves hc ht⟩

theorem exact_strict_at_kko (h : RuntimeOracleLP.ExactSeparationFeasibility)
    {ordinary : RuntimeMetricOutput.OrdinarySolver}
    (ho : RuntimeMetricOutput.OrdinaryCorrect kko ordinary)
    (ht : ComputableInPolyTime ordinary RuntimeMetricOutput.metricTapeEnc RuntimeMetricOutput.cityEnc) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (strictRun opt (kko/2) (metricBranch ordinary))
        RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (strictRun opt (kko/2) (metricBranch ordinary) p)
          (3/2-(1/10^108)/16) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  obtain ⟨opt,hc,topt⟩ := RuntimeDiscountedOptimize.exists_lp_free_optimizer_from_feasibility K h
  have heq : 2*(kko/2) = kko := by ring
  have hη : 0 < kko/2 := div_pos kko_pos (by norm_num)
  have hη' : kko/2 < 1 := (div_lt_iff₀ (by norm_num : (0:ℚ)<2)).mpr (by linarith only [kko_range])
  have hm : RuntimeStrictBudget.MetricCorrect (2*(kko/2)) (metricBranch ordinary) :=
    heq.symm ▸ RuntimeMetricOutput.metricBranch_correct ho kko_range
  obtain ⟨hK,hcorr⟩ := RuntimeLPFree.uniform_strict hc topt hη hη' hm (RuntimeMetricOutput.metricBranch_time ht)
  have hfac : (3/2-(2*(kko/2))^3/16 : ℚ) = 3/2-(1/10^108)/16 := by rw [heq,kko_cube]
  exact ⟨opt,hK,fun p hp conn => hfac ▸ hcorr p hp conn⟩

theorem exact_mixed_at_kko (h : RuntimeOracleLP.ExactSeparationFeasibility)
    {ordinary : RuntimeMetricOutput.OrdinarySolver}
    (ho : RuntimeMetricOutput.OrdinaryCorrect kko ordinary)
    (ht : ComputableInPolyTime ordinary RuntimeMetricOutput.metricTapeEnc RuntimeMetricOutput.cityEnc) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (RuntimeMixed.runWith RuntimeMixed.kkoChain (strictRun opt (kko/2) (metricBranch ordinary)))
        RuntimeMixed.inputEnc RuntimeMixed.outputEnc ∧
      ∀ p (hp : RuntimeMixed.InputValid p), Connected (RuntimeInputV9.typedGraph p.1 hp.base) →
        RuntimeMixed.Correct p hp (RuntimeMixed.runWith RuntimeMixed.kkoChain
          (strictRun opt (kko/2) (metricBranch ordinary)) p) (3/2-(1/10^108)/24) := by
  obtain ⟨opt,hK,hS⟩ := exact_strict_at_kko h ho ht
  exact ⟨opt,RuntimeMixed.kko_mixed_transfer hK hS⟩

theorem compressed_three_halves (h : RuntimeOracleLP.ExactSeparationFeasibility)
    {F : RuntimeStrong.FTInput → RuntimeStrong.Weights} (hc : RuntimeStrong.FTCorrect F)
    (ht : ComputableInPolyTime F RuntimeStrong.ftInputEnc RuntimeStrong.weightsEnc) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (run (RuntimeStrong.run (RuntimeStrong.reduce F) opt))
        RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (run (RuntimeStrong.run (RuntimeStrong.reduce F) opt) p) (3/2) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  obtain ⟨opt,hopt,topt⟩ := RuntimeDiscountedOptimize.exists_lp_free_optimizer_from_feasibility K h
  exact ⟨opt,RuntimeStrong.uniform_lpFree hc ht hopt topt⟩

/-- Strict endpoint with native subtour LP optimization and only the
ordinary-metric post-LP rounding theorem supplied as a subroutine. -/
theorem exact_strict_at_kko_from_rounder (h : RuntimeOracleLP.ExactSeparationFeasibility)
    {rounder : RuntimeSubtour.Rounder}
    (ho : RuntimeSubtour.GivenOptimalCorrect kko rounder)
    (ht : ComputableInPolyTime rounder RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (strictRun opt (kko/2) (metricBranch (RuntimeSubtour.withLP rounder)))
        RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (strictRun opt (kko/2) (metricBranch (RuntimeSubtour.withLP rounder)) p)
          (3/2-(1/10^108)/16) :=
  exact_strict_at_kko h (RuntimeSubtour.withLP_correct ho (by have := kko_range; linarith))
    (RuntimeSubtour.withLP_time ht)

theorem exact_mixed_at_kko_from_rounder (h : RuntimeOracleLP.ExactSeparationFeasibility)
    {rounder : RuntimeSubtour.Rounder}
    (ho : RuntimeSubtour.GivenOptimalCorrect kko rounder)
    (ht : ComputableInPolyTime rounder RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (RuntimeMixed.runWith RuntimeMixed.kkoChain
        (strictRun opt (kko/2) (metricBranch (RuntimeSubtour.withLP rounder))))
        RuntimeMixed.inputEnc RuntimeMixed.outputEnc ∧
      ∀ p (hp : RuntimeMixed.InputValid p), Connected (RuntimeInputV9.typedGraph p.1 hp.base) →
        RuntimeMixed.Correct p hp (RuntimeMixed.runWith RuntimeMixed.kkoChain
          (strictRun opt (kko/2) (metricBranch (RuntimeSubtour.withLP rounder))) p)
          (3/2-(1/10^108)/24) :=
  exact_mixed_at_kko h (RuntimeSubtour.withLP_correct ho (by have := kko_range; linarith))
    (RuntimeSubtour.withLP_time ht)

#print axioms exact_strict_at_kko_from_rounder
#print axioms exact_mixed_at_kko_from_rounder
#print axioms exact_three_halves
#print axioms exact_strict_at_kko
#print axioms exact_mixed_at_kko
#print axioms compressed_three_halves
end PCTSP.RuntimeMainFeasibility
