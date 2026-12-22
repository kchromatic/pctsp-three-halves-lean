module

public import PCTSP.RuntimePipelineV9
public import PCTSP.RuntimePreprocessTimeV9
public import PCTSP.NativeAssemblyV8

@[expose] public section

namespace PCTSP.RuntimePipeline
open Turing.MultiTapeTM

/-- The complete encoded candidate algorithm runs in polynomial bit
time. This theorem concerns its computation, with the remaining native
semantic refinement asserted separately. -/
theorem run_time (K : RuntimeJoinInput.KBound) :
    ComputableInPolyTime (run K) RuntimeInputV9.inputEnc outputEnc :=
  runWith_time K RuntimePreprocess.preprocess_time

/-- A fixed kernel bound exists independently of the input graph; it is
not an oracle or an input-specific advice value. -/
theorem uniform_time : ∃ K : RuntimeJoinInput.KBound,
    ComputableInPolyTime (run K) RuntimeInputV9.inputEnc outputEnc := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  exact ⟨K,run_time K⟩

#print axioms run_time
#print axioms uniform_time
end PCTSP.RuntimePipeline
