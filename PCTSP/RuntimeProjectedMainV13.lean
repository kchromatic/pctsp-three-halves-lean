module

public import PCTSP.RuntimeProjectedCorrectV13
public import PCTSP.RuntimeLPFreeCountedBoundV12
public import PCTSP.RuntimeMainNativeV12

@[expose] public section

/-! The projected solver as the actual optimizer inside the approximation
algorithm. Both the bit-time and counted endpoints specify the same
compressed implementation. The strict transfer is parameterized by ε. -/
namespace PCTSP.RuntimeProjected
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDirection (Params paramsEnc)
open ProjectedBoxV12
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

open Model Transfer ExecutableGrowthV8.Counted
open FrankTardos (nativeCompress nativeCompress_time nativeCompress_correct)
open RuntimeJoinInput (KBound)
open RuntimeLPFree (run strictRun)
open RuntimeLPFree.Counted (runW fullCap runW_spec)
open RuntimeMetricOutput (metricBranch)

def compressed (K : KBound) : RuntimeLPFree.Optimizer :=
  RuntimeStrong.run (RuntimeStrong.reduce nativeCompress) (optimize (native K))

theorem compressed_correct (K : KBound) : RuntimeLPFree.OptimizerCorrect (compressed K) :=
  RuntimeStrong.lpFreeCorrect nativeCompress_correct (optimizer_correct K)

theorem compressed_time (K : KBound) :
    ComputableInPolyTime (compressed K) paramsEnc RuntimeStrong.resultEnc :=
  RuntimeStrong.run_time nativeCompress_time (optimize_time (native_time K))

theorem standalone :
    ∃ K : KBound, RuntimeStrong.Exact (optimize (native K)) ∧
      ComputableInPolyTime (optimize (native K)) paramsEnc RuntimeStrong.resultEnc ∧
      RuntimeStrong.Exact (compressed K) ∧
      ComputableInPolyTime (compressed K) paramsEnc RuntimeStrong.resultEnc := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  refine ⟨K,standalone_exact K,optimize_time (native_time K),?_,compressed_time K⟩
  intro V E _ _ _ _ n m g v k T D R l w ht hr hR conn hl hw hl₀ hf
  exact RuntimeStrong.run_spec g v k T D R l w nativeCompress_correct (standalone_exact K)
    ht hr hR conn hl hw hl₀ hf

theorem three_halves :
    ∃ K : KBound,
      ComputableInPolyTime (run (optimize (native K))) RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (run (optimize (native K)) p) (3/2) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  exact ⟨K,RuntimeLPFree.uniform_three_halves (optimizer_correct K) (optimize_time (native_time K))⟩

/-- Counted compression and postprocessing with the same graph-size cap
as the original native theorem. The optimizer replay operates only on compressed tapes. -/
theorem counted_three_halves :
    ∃ (K : KBound) (f : RuntimeLPFree.Input → Work RuntimeLPFree.Output) (C e H d A b : ℕ),
      ComputableInPolyTime (run (compressed K)) RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      PolyBounded (fun z : ℕ × ℕ => z.1+z.2) (fun z => fullCap C e H d A b z.1 z.2) ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        (f p).val = run (compressed K) p ∧ RuntimePipeline.Correct p hp (f p).val (3/2) ∧
        (f p).steps ≤ fullCap C e H d A b (RuntimeInputV9.n p) (RuntimeInputV9.m p) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  have hc : RuntimeLPFree.OptimizerCorrect (compressed K) := compressed_correct K
  obtain ⟨ow,C,e,H,d,hw⟩ := RuntimeStrong.exists_countedRun_packed (optimize_time (native_time K))
  obtain ⟨finishW,A,b,hf⟩ := RuntimeFinal.Counted.exists_finishW
  refine ⟨K,runW ow finishW,C,e,H,d,A,b,RuntimeLPFree.run_time (compressed_time K),
    RuntimeLPFree.Counted.fullCap_poly _ _ _ _ _ _,?_⟩
  intro p hp conn
  obtain ⟨he,hb⟩ := runW_spec hc hw hf p hp conn
  exact ⟨he,by rw [he]; exact RuntimeLPFree.run_spec p hp hc conn,hb⟩

def strict (K : KBound) (ε : ℚ) (r : RuntimeSubtour.Rounder) :=
  strictRun (optimize (native K)) (ε/2) (metricBranch (RuntimeSubtour.withLP r))

/-- The metric LP is solved internally. Only the timed rounding step on
its optimal solution appears as a premise. -/
theorem strict_transfer {ε : ℚ} (hε : 0 < ε) (hu : ε ≤ 1/2)
    {r : RuntimeSubtour.Rounder} (hr : RuntimeSubtour.GivenOptimalCorrect ε r)
    (ht : ComputableInPolyTime r RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc) :
    ∃ K : KBound, ComputableInPolyTime (strict K ε r) RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (strict K ε r p) (3/2-ε^3/16) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  have he : 2*(ε/2) = ε := by ring
  have hm : RuntimeStrictBudget.MetricCorrect (2*(ε/2)) (metricBranch (RuntimeSubtour.withLP r)) :=
    he.symm ▸ RuntimeMetricOutput.metricBranch_correct (RuntimeSubtour.withLP_correct hr (by linarith)) hu
  obtain ⟨ht',hc⟩ := RuntimeLPFree.uniform_strict (optimizer_correct K) (optimize_time (native_time K))
    (show 0 < ε/2 by linarith) (by linarith) hm
    (RuntimeMetricOutput.metricBranch_time (RuntimeSubtour.withLP_time ht))
  rw [he] at hc
  exact ⟨K,ht',hc⟩

theorem mixed_transfer {ε : ℚ} (hε : 0 < ε) (hu : ε ≤ 1/2)
    {r : RuntimeSubtour.Rounder} (hr : RuntimeSubtour.GivenOptimalCorrect ε r)
    (ht : ComputableInPolyTime r RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc)
    (k : ℕ) (hk : 72/ε^3 ≤ (k:ℚ)) :
    ∃ K : KBound, ComputableInPolyTime (RuntimeMixed.runWith k (strict K ε r))
        RuntimeMixed.inputEnc RuntimeMixed.outputEnc ∧
      ∀ p (hp : RuntimeMixed.InputValid p), Connected (RuntimeInputV9.typedGraph p.1 hp.base) →
        RuntimeMixed.Correct p hp (RuntimeMixed.runWith k (strict K ε r) p) (3/2-ε^3/24) := by
  obtain ⟨K,hK,hA⟩ := strict_transfer hε hu hr ht
  have hk0 : 0 < k := by exact_mod_cast (div_pos (by norm_num : (0:ℚ)<72) (pow_pos hε 3)).trans_le hk
  have ha : 0 ≤ (3/2-ε^3/16) := by
    have := pow_le_pow_left₀ hε.le hu 3
    linarith
  refine ⟨K,RuntimeMixed.runWith_time k hK,fun p h conn => ?_⟩
  exact RuntimeMixed.Correct.mono p h (RuntimeMixed.strict_factor hε hk)
    (RuntimeMixed.runWith_correct p h k hk0 ha hA conn)

end PCTSP.RuntimeProjected
