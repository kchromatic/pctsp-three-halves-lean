module

public import PCTSP.RuntimeMainHalfMarginV12
public import PCTSP.RuntimeThresholdNativeV12

@[expose] public section

/-! No external LP or threshold feasibility algorithm in the baseline. -/
namespace PCTSP.RuntimeMainNativeV12
open Turing.MultiTapeTM ComputableInPolyTime Model Transfer
open WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeLPFree (run strictRun)
open RuntimeMetricOutput (metricBranch)
open RuntimeIntegerThreshold (upperInt upperInt_time)
open RuntimeThresholdNativeV12 (solve solve_correct solve_time)
open RuntimeHalfMarginV12 (Params paramsEnc)
set_option maxHeartbeats 1500000

theorem three_halves :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (run opt) RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (run opt p) (3/2) :=
  RuntimeHalfMarginV12.uniform_three_halves solve_correct upperInt_time solve_time

theorem compressed_three_halves :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (run (RuntimeStrong.run (RuntimeStrong.reduce FrankTardos.nativeCompress) opt))
        RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (run (RuntimeStrong.run (RuntimeStrong.reduce FrankTardos.nativeCompress) opt) p) (3/2) :=
  RuntimeHalfMarginV12.uniform_compressed_three_halves solve_correct upperInt_time solve_time

theorem standalone :
    ∃ sol : Params → RuntimeStrong.Result,
      RuntimeStrong.Exact (RuntimeStrong.run (RuntimeStrong.reduce FrankTardos.nativeCompress) sol) ∧
      ComputableInPolyTime (RuntimeStrong.run (RuntimeStrong.reduce FrankTardos.nativeCompress) sol)
        paramsEnc RuntimeStrong.resultEnc ∧
      (∃ d : ℕ, ComputableInOWithOutput (fun q : RuntimeStrong.Compressed => sol q.1)
        RuntimeStrong.compressedEnc RuntimeStrong.resultEnc
        (fun q => (RuntimeStrong.budget q.1+1)^d) (fun q => (RuntimeStrong.budget q.1+1)^d)) :=
  RuntimeHalfMarginV12.uniform_standalone solve_correct upperInt_time solve_time

theorem strict_at_kko {rounder : RuntimeSubtour.Rounder}
    (ho : RuntimeSubtour.GivenOptimalCorrect kko rounder)
    (ht : ComputableInPolyTime rounder RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (strictRun opt (kko/2) (metricBranch (RuntimeSubtour.withLP rounder)))
        RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (strictRun opt (kko/2) (metricBranch (RuntimeSubtour.withLP rounder)) p)
          (3/2-(1/10^108)/16) :=
  RuntimeHalfMarginV12.uniform_strict_at_kko solve_correct upperInt_time solve_time ho ht

theorem mixed_at_kko {rounder : RuntimeSubtour.Rounder}
    (ho : RuntimeSubtour.GivenOptimalCorrect kko rounder)
    (ht : ComputableInPolyTime rounder RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (RuntimeMixed.runWith RuntimeMixed.kkoChain
        (strictRun opt (kko/2) (metricBranch (RuntimeSubtour.withLP rounder))))
        RuntimeMixed.inputEnc RuntimeMixed.outputEnc ∧
      ∀ p (hp : RuntimeMixed.InputValid p), Connected (RuntimeInputV9.typedGraph p.1 hp.base) →
        RuntimeMixed.Correct p hp (RuntimeMixed.runWith RuntimeMixed.kkoChain
          (strictRun opt (kko/2) (metricBranch (RuntimeSubtour.withLP rounder))) p) (3/2-(1/10^108)/24) :=
  RuntimeHalfMarginV12.uniform_mixed_at_kko solve_correct upperInt_time solve_time ho ht

#print axioms three_halves
#print axioms compressed_three_halves
#print axioms standalone
#print axioms strict_at_kko
#print axioms mixed_at_kko
end PCTSP.RuntimeMainNativeV12
