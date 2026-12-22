module

public import PCTSP.FrankTardosLLLV11
public import PCTSP.RuntimeMainFeasibilityV11
public import PCTSP.RuntimeStandaloneFeasibilityV11
public import PCTSP.RuntimeLPFreeReferenceV10

@[expose] public section

/-! Composition using the actual Frank--Tardos function, rather than a
hypothetical sign-preserving compressor. Correctness is unconditional
for the exact reference optimizer, whose runtime is exponential. -/
namespace PCTSP.RuntimeStrong
open Turing.MultiTapeTM ComputableInPolyTime Model
open FrankTardos

theorem native_reference_correct (p : RuntimeInputV9.Input) (h : RuntimeInputV9.Valid p)
    (conn : Connected (RuntimeInputV9.typedGraph p h)) :
    RuntimePipeline.Correct p h
      (RuntimeLPFree.run (run (reduce nativeCompress) RuntimeLPFree.Reference.optimize) p) (3/2) :=
  RuntimeLPFree.run_spec p h (lpFreeCorrect nativeCompress_correct RuntimeLPFree.Reference.optimize_correct) conn

/-- Only the runtime of the explicit compressor and the generic exact
threshold-feasibility routine remain premises. No sign-preservation
or small-coefficient theorem is assumed. -/
theorem native_compressed_three_halves
    (h : RuntimeOracleLP.ExactSeparationFeasibility)
    (tF : ComputableInPolyTime nativeCompress ftInputEnc weightsEnc) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (RuntimeLPFree.run (run (reduce nativeCompress) opt))
        RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (RuntimeLPFree.run (run (reduce nativeCompress) opt) p) (3/2) :=
  RuntimeMainFeasibility.compressed_three_halves h nativeCompress_correct tF

theorem native_standalone_feasibility
    (h : RuntimeOracleLP.ExactSeparationFeasibility)
    (tF : ComputableInPolyTime nativeCompress ftInputEnc weightsEnc) :
    ∃ solve : Params → Result, Exact (run (reduce nativeCompress) solve) ∧
      ComputableInPolyTime (run (reduce nativeCompress) solve) paramsEnc resultEnc ∧
      (∃ d : ℕ, ComputableInOWithOutput (fun q : Compressed => solve q.1) compressedEnc resultEnc
        (fun q => (budget q.1+1)^d) (fun q => (budget q.1+1)^d)) :=
  standalone_feasibility nativeCompress_correct tF h

#print axioms native_reference_correct
#print axioms native_compressed_three_halves
#print axioms native_standalone_feasibility
end PCTSP.RuntimeStrong
