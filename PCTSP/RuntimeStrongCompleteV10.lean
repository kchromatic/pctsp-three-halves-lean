module

public import PCTSP.RuntimeStrongV10
public import PCTSP.RuntimeStrongPreprocessV10
public import PCTSP.RuntimeDiscountedStandaloneV10

@[expose] public section

/-! Composition of Appendix A.3's special reduction with the generic
exact rational separation-to-optimization interface. Both remaining
external computational theorems are visible as hypotheses. -/
namespace PCTSP.RuntimeStrong
open Model Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut

theorem uniform_lpFree_oracle {F : FTInput → Weights}
    (hF : FTCorrect F) (tF : ComputableInPolyTime F ftInputEnc weightsEnc)
    (hO : RuntimeOracleLP.ExactSeparationOptimization) :
    ∃ solve : Params → Result,
      RuntimeLPFree.OptimizerCorrect (run (reduce F) solve) ∧
      (∃ d : ℕ, ComputableInOWithOutput (fun q : Compressed => solve q.1) compressedEnc resultEnc
        (fun q => (budget q.1+1)^d) (fun q => (budget q.1+1)^d)) ∧
      ComputableInPolyTime (RuntimeLPFree.run (run (reduce F) solve)) RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ (p : RuntimeLPFree.Input) (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h (RuntimeLPFree.run (run (reduce F) solve) p) (3/2) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  obtain ⟨solve,hS,tS⟩ := RuntimeDiscountedOptimize.exists_lp_free_optimizer K hO
  exact ⟨solve,lpFreeCorrect hF hS,compressed_machine tS,uniform_lpFree hF tF hS tS⟩

#print axioms uniform_lpFree_oracle
end PCTSP.RuntimeStrong

namespace PCTSP.RuntimeStrong
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model

/-- Connectivity and even parity provide a feasible fractional join
without needing to invoke or assume a join existence oracle. -/
theorem connected_feasible {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    (g : Graph V E) (T : Finset V) (hc : Connected g) (ht : Even T.card) :
    EJ.Feas g T (fun _ => 1) := by
  refine ⟨fun _ => by norm_num,?_⟩
  intro S hs
  have hn : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hs
    simp [oddCut] at hs
  have hproper : S ≠ univ := by
    intro he
    rw [he] at hs
    have hh : Odd T.card := by simpa [oddCut] using hs
    exact (Nat.not_even_iff_odd.mpr hh) ht
  have hh := card_pos.mpr (hc S hn hproper)
  simp only [mass,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (show 1 ≤ (g.cut S).card by omega)

/-- Standalone discounted optimizer fulfills the precise integral
minimum contract used by Appendix A.3, even when the incoming forest
has not been constructed: the standalone routine reconstructs one. -/
theorem standalone_exact (K : RuntimeJoinInput.KBound) {opt : RuntimeDiscountedOptimize.Solver}
    (hc : RuntimeDiscountedOptimize.SolverCorrect opt) :
    Exact (RuntimeDiscountedOptimize.standalone K opt) := by
  intro V E _ _ _ _ n m g v k T D regions l w ht hr hR hconn hl hw hl0 hf
  obtain ⟨J,hraw,hbest,hm,_⟩ := RuntimeDiscountedOptimize.standalone_spec K hc g v k T D regions l w ht
    (fun A hA C hC => (hR C hC).2.2 A hA) hf (fun C hC => (hR C hC).2.1)
    hl hw hr ⟨fun _ => 1,connected_feasible g T hconn ht⟩
  exact ⟨J,hraw,hbest,hm⟩

/-- Standalone pricing (not just the PCTSP-specific invocation) has
exact semantics and bit-polynomial time after Frank–Tardos compression,
conditional only on the two external algorithms. -/
theorem standalone_oracle {F : FTInput → Weights}
    (hF : FTCorrect F) (tF : ComputableInPolyTime F ftInputEnc weightsEnc)
    (hO : RuntimeOracleLP.ExactSeparationOptimization) :
    ∃ solve : Params → Result, Exact (run (reduce F) solve) ∧
      ComputableInPolyTime (run (reduce F) solve) paramsEnc resultEnc ∧
      (∃ d : ℕ, ComputableInOWithOutput (fun q : Compressed => solve q.1) compressedEnc resultEnc
        (fun q => (budget q.1+1)^d) (fun q => (budget q.1+1)^d)) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  obtain ⟨opt,ht,hc⟩ := RuntimeDiscountedOptimize.exists_solver_from_oracle hO
  let solve := RuntimeDiscountedOptimize.standalone K opt
  have hs := standalone_exact K hc
  have ts := RuntimeDiscountedOptimize.standalone_time K ht
  refine ⟨solve,?_,run_time tF ts,compressed_machine ts⟩
  intro V E _ _ _ _ n m g v k T D regions l w he hr hR hconn hl hw hl0 hf
  exact run_spec g v k T D regions l w hF hs he hr hR hconn hl hw hl0 hf

#print axioms standalone_oracle
end PCTSP.RuntimeStrong
