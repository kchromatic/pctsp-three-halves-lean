module

public import PCTSP.RuntimeStrongFTV11
public import PCTSP.FrankTardosNativeTimeV11

@[expose] public section

namespace PCTSP.RuntimeStrong
open Turing.MultiTapeTM ComputableInPolyTime Model FrankTardos

/-- Both Frank--Tardos promises are now discharged by actual source code.
The generic exact threshold-feasibility theorem is the only external
algorithm in this polynomial bit-time endpoint. -/
theorem native_uniform_three_halves
    (h : RuntimeOracleLP.ExactSeparationFeasibility) :
    ∃ opt : RuntimeLPFree.Optimizer,
      ComputableInPolyTime (RuntimeLPFree.run (run (reduce nativeCompress) opt))
        RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        RuntimePipeline.Correct p hp (RuntimeLPFree.run (run (reduce nativeCompress) opt) p) (3/2) :=
  native_compressed_three_halves h nativeCompress_time

theorem native_uniform_standalone
    (h : RuntimeOracleLP.ExactSeparationFeasibility) :
    ∃ solve : Params → Result, Exact (run (reduce nativeCompress) solve) ∧
      ComputableInPolyTime (run (reduce nativeCompress) solve) paramsEnc resultEnc ∧
      (∃ d : ℕ, ComputableInOWithOutput (fun q : Compressed => solve q.1) compressedEnc resultEnc
        (fun q => (budget q.1+1)^d) (fun q => (budget q.1+1)^d)) :=
  native_standalone_feasibility h nativeCompress_time

#print axioms native_uniform_three_halves
#print axioms native_uniform_standalone
end PCTSP.RuntimeStrong
