module

public import PCTSP.RuntimeHalfMarginV12

@[expose] public section

/-! Composition using threshold feasibility rather than general exact LP. -/
namespace PCTSP.RuntimeHalfMarginV12
open Turing.MultiTapeTM ComputableInPolyTime Model Transfer
open WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeLPFree (run strictRun)
open RuntimeMetricOutput (metricBranch)
set_option maxHeartbeats 1500000

theorem uniform_three_halves {high : Params → ℕ} {f : Feas}
    (hc : ThresholdCorrect high f)
    (hh : ComputableInPolyTime high paramsEnc encNat)
    (hf : ComputableInPolyTime f (encProd paramsEnc encNat) feasEnc) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (run opt) RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (run opt p) (3/2) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  exact ⟨optimize K high f,RuntimeLPFree.uniform_three_halves (optimize_correct K hc) (optimize_time K hh hf)⟩

theorem uniform_compressed_three_halves {high : Params → ℕ} {f : Feas}
    (hc : ThresholdCorrect high f)
    (hh : ComputableInPolyTime high paramsEnc encNat)
    (hf : ComputableInPolyTime f (encProd paramsEnc encNat) feasEnc) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (run (RuntimeStrong.run (RuntimeStrong.reduce FrankTardos.nativeCompress) opt))
        RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (run (RuntimeStrong.run (RuntimeStrong.reduce FrankTardos.nativeCompress) opt) p) (3/2) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  exact ⟨optimize K high f,RuntimeStrong.uniform_lpFree FrankTardos.nativeCompress_correct
    FrankTardos.nativeCompress_time (optimize_correct K hc) (optimize_time K hh hf)⟩

theorem uniform_standalone {high : Params → ℕ} {f : Feas}
    (hc : ThresholdCorrect high f)
    (hh : ComputableInPolyTime high paramsEnc encNat)
    (hf : ComputableInPolyTime f (encProd paramsEnc encNat) feasEnc) :
    ∃ sol : Params → RuntimeStrong.Result,
      RuntimeStrong.Exact (RuntimeStrong.run (RuntimeStrong.reduce FrankTardos.nativeCompress) sol) ∧
      ComputableInPolyTime (RuntimeStrong.run (RuntimeStrong.reduce FrankTardos.nativeCompress) sol)
        paramsEnc RuntimeStrong.resultEnc ∧
      (∃ d : ℕ, ComputableInOWithOutput (fun q : RuntimeStrong.Compressed => sol q.1)
        RuntimeStrong.compressedEnc RuntimeStrong.resultEnc
        (fun q => (RuntimeStrong.budget q.1+1)^d) (fun q => (RuntimeStrong.budget q.1+1)^d)) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  let sol := standalone K high f
  have hs := standalone_exact K hc
  have ts := standalone_time K hh hf
  refine ⟨sol,?_,RuntimeStrong.run_time FrankTardos.nativeCompress_time ts,RuntimeStrong.compressed_machine ts⟩
  intro V E _ _ _ _ n m g v k T D regions l w he hr hR hconn hl hw hl0 hfree
  exact RuntimeStrong.run_spec g v k T D regions l w FrankTardos.nativeCompress_correct hs he hr hR hconn hl hw hl0 hfree

theorem uniform_strict_at_kko {high : Params → ℕ} {f : Feas}
    (hc : ThresholdCorrect high f)
    (hh : ComputableInPolyTime high paramsEnc encNat)
    (hf : ComputableInPolyTime f (encProd paramsEnc encNat) feasEnc)
    {rounder : RuntimeSubtour.Rounder}
    (ho : RuntimeSubtour.GivenOptimalCorrect kko rounder)
    (ht : ComputableInPolyTime rounder RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (strictRun opt (kko/2) (metricBranch (RuntimeSubtour.withLP rounder)))
        RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (strictRun opt (kko/2) (metricBranch (RuntimeSubtour.withLP rounder)) p)
          (3/2-(1/10^108)/16) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  let opt := optimize K high f
  have hopt : RuntimeLPFree.OptimizerCorrect opt := optimize_correct K hc
  have topt := optimize_time K hh hf
  have heq : 2*(kko/2) = kko := by ring
  have hη : 0 < kko/2 := div_pos kko_pos (by norm_num)
  have hη' : kko/2 < 1 := (div_lt_iff₀ (by norm_num : (0:ℚ)<2)).mpr (by linarith only [kko_range])
  have ho' := RuntimeSubtour.withLP_correct ho (by have := kko_range; linarith)
  have ht' := RuntimeSubtour.withLP_time ht
  have hm : RuntimeStrictBudget.MetricCorrect (2*(kko/2)) (metricBranch (RuntimeSubtour.withLP rounder)) :=
    heq.symm ▸ RuntimeMetricOutput.metricBranch_correct ho' kko_range
  obtain ⟨hK,hcorr⟩ := RuntimeLPFree.uniform_strict hopt topt hη hη' hm (RuntimeMetricOutput.metricBranch_time ht')
  have hfac : (3/2-(2*(kko/2))^3/16 : ℚ) = 3/2-(1/10^108)/16 := by rw [heq,kko_cube]
  exact ⟨opt,hK,fun p hp conn => hfac ▸ hcorr p hp conn⟩

theorem uniform_mixed_at_kko {high : Params → ℕ} {f : Feas}
    (hc : ThresholdCorrect high f)
    (hh : ComputableInPolyTime high paramsEnc encNat)
    (hf : ComputableInPolyTime f (encProd paramsEnc encNat) feasEnc)
    {rounder : RuntimeSubtour.Rounder}
    (ho : RuntimeSubtour.GivenOptimalCorrect kko rounder)
    (ht : ComputableInPolyTime rounder RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (RuntimeMixed.runWith RuntimeMixed.kkoChain
        (strictRun opt (kko/2) (metricBranch (RuntimeSubtour.withLP rounder))))
        RuntimeMixed.inputEnc RuntimeMixed.outputEnc ∧
      ∀ p (hp : RuntimeMixed.InputValid p), Connected (RuntimeInputV9.typedGraph p.1 hp.base) →
        RuntimeMixed.Correct p hp (RuntimeMixed.runWith RuntimeMixed.kkoChain
          (strictRun opt (kko/2) (metricBranch (RuntimeSubtour.withLP rounder))) p) (3/2-(1/10^108)/24) := by
  obtain ⟨opt,hK,hS⟩ := uniform_strict_at_kko hc hh hf ho ht
  exact ⟨opt,RuntimeMixed.kko_mixed_transfer hK hS⟩

#print axioms uniform_three_halves
#print axioms uniform_compressed_three_halves
#print axioms uniform_standalone
#print axioms uniform_strict_at_kko
#print axioms uniform_mixed_at_kko
end PCTSP.RuntimeHalfMarginV12
