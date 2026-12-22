module

public import PCTSP.RuntimeStrongCountedSolverV12
public import PCTSP.RuntimeThresholdNativeV12

@[expose] public section

/-! Native counted optimizer for the discounted-join problem. The
weights are first reduced by the counted Frank--Tardos routine, then
the exact integer-threshold machine is replayed only on the bounded
compressed tape. -/
namespace PCTSP.RuntimeNativeCountedV12
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open ExecutableGrowthV8.Counted FrankTardos
open Finset Model RuntimeGraphOps
open RuntimeStrong (Params paramsEnc Result resultEnc runCap)
open RuntimeIntegerThreshold (upperInt upperInt_time)
open RuntimeThresholdNativeV12 (solve solve_time solve_correct)
set_option maxHeartbeats 1500000

/-- Standalone exact discounted join on the original input weights,
with a dimension-only bound on the counted implementation. -/
theorem standalone_counted :
    ∃ (sol : Params → Result) (runW : Params → Work Result) (C e K f : ℕ),
      RuntimeStrong.Exact (RuntimeStrong.run (RuntimeStrong.reduce nativeCompress) sol) ∧
      (∀ (V E : Type) [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
        {nv ne : ℕ} (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
        (T : Finset V) (D : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ),
        regions.Nodup →
        let p := RuntimeDirection.pack g v k T D regions l w
        (runW p).val = RuntimeStrong.run (RuntimeStrong.reduce nativeCompress) sol p ∧
          (runW p).steps ≤ runCap C e K f nv ne regions.length) := by
  obtain ⟨KB⟩ := NativeAssemblyV8.nativeKernelBound_exists
  let sol := RuntimeHalfMarginV12.standalone KB upperInt solve
  have ht : ComputableInPolyTime sol paramsEnc resultEnc :=
    RuntimeHalfMarginV12.standalone_time KB upperInt_time solve_time
  have he : RuntimeStrong.Exact sol :=
    RuntimeHalfMarginV12.standalone_exact KB solve_correct
  obtain ⟨runW,C,e,K,f,hRun⟩ := RuntimeStrong.exists_countedRun ht
  refine ⟨sol,runW,C,e,K,f,?_,?_⟩
  · intro V E _ _ _ _ nv ne g v k T D regions l w hT hreg hR hconn hl hw hl0 hf
    exact RuntimeStrong.run_spec g v k T D regions l w nativeCompress_correct he
      hT hreg hR hconn hl hw hl0 hf
  · intro V E _ _ _ _ nv ne g v k T D regions l w hreg p
    have h₁ : (RuntimeStrong.weights p).1.length = RuntimeStrong.m p := by
      change (RuntimeStrong.weights (RuntimeDirection.pack g v k T D regions l w)).1.length = _
      rw [RuntimeStrong.weights_pack,RuntimeStrong.m_pack]
      simp
    have h₂ : (RuntimeStrong.weights p).2.length = RuntimeStrong.s p := by
      change (RuntimeStrong.weights (RuntimeDirection.pack g v k T D regions l w)).2.length = _
      rw [RuntimeStrong.weights_pack,RuntimeStrong.s_pack]
      simp
    have hb := RuntimeStrong.reduce_small g v k T D regions l w nativeCompress_correct hreg
    have h := hRun p h₁ h₂ hb
    refine ⟨h.1,?_⟩
    simpa only [RuntimeStrong.n_pack,RuntimeStrong.m_pack,RuntimeStrong.s_pack,p] using h.2

/-- The same counted implementation in its growth-forest interface.
The number of regions is at most twice the vertex count, so the bound
has just the graph dimensions and no numeric-weight parameter. -/
theorem growth_optimizer_counted :
    ∃ (opt : RuntimeLPFree.Optimizer) (runW : Params → Work Result) (C e K f : ℕ),
      RuntimeLPFree.OptimizerCorrect (RuntimeStrong.run (RuntimeStrong.reduce nativeCompress) opt) ∧
      (∀ (V E : Type) [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
        (nv ne : ℕ) (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
        {R : Finset V} (fr : Growth.Forest g R) (T : Finset V)
        (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ),
        regions.Nodup → regions.toFinset ⊆ fr.fam →
        let p := RuntimeDirection.pack g v k T fr.D regions l w
        (runW p).val = RuntimeStrong.run (RuntimeStrong.reduce nativeCompress) opt p ∧
          (runW p).steps ≤ runCap C e K f nv ne (2*nv)) := by
  obtain ⟨KB⟩ := NativeAssemblyV8.nativeKernelBound_exists
  let opt := RuntimeHalfMarginV12.optimize KB upperInt solve
  have ht : ComputableInPolyTime opt paramsEnc resultEnc :=
    RuntimeHalfMarginV12.optimize_time KB upperInt_time solve_time
  have he : RuntimeLPFree.OptimizerCorrect opt :=
    RuntimeHalfMarginV12.optimize_correct KB solve_correct
  obtain ⟨runW,C,e,K,f,hRun⟩ := RuntimeStrong.exists_countedRun_packed ht
  exact ⟨opt,runW,C,e,K,f,RuntimeStrong.lpFreeCorrect nativeCompress_correct he,hRun⟩

#print axioms standalone_counted
#print axioms growth_optimizer_counted

end PCTSP.RuntimeNativeCountedV12
