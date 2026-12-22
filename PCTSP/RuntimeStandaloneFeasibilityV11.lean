module

public import PCTSP.RuntimeOracleEpigraphV11
public import PCTSP.RuntimeStrongCompleteV10

@[expose] public section

/-! The standalone discounted problem under exactly the free laminar
promises needed by the manuscript. This replaces the more general exact
optimizer hypothesis by threshold feasibility, including the strongly
compressed implementation. -/
namespace PCTSP.RuntimeDiscountedOptimize
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
open RuntimeDiscountedSeparator (Params paramsEnc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

theorem optimize_laminar_general_spec (K : RuntimeJoinInput.KBound) {opt : Solver} (hc : LaminarSolverCorrect opt)
    {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (k : E ≃ Fin M)
    (T : Finset V) (D : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (htEven : Even T.card)
    (lam : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hwfree : Contraction.FreeInterior g regions.toFinset l)
    (hacyc : ExecutableRestoreV8.Acyclic g D)
    (hfree : Contraction.FreeInterior g regions.toFinset (ExecutableRestoreV8.indicator D))
    (ht : ∀ C ∈ regions.toFinset, Disjoint T C)
    (hl0 : ∀ e ∈ D, l e = 0)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ regions.toFinset, 0 ≤ w C)
    (hreg : regions.Nodup) (hne : ∃ z, EJ.Feas g T z) :
    ∃ J, optimize K opt (RuntimeDirection.pack g v k T D regions l w) = (true,mask k J) ∧
      Join g T J ∧ Minimal g T J ∧
      ∀ z, EJ.Feas g T z → Model.score g l regions.toFinset w J ≤
        Interpolation.energy g l regions.toFinset w z := by
  obtain ⟨z,s,ha,hopt⟩ := hc g v k T D regions l w htEven lam ht hwfree hl hw hreg hne
  have hz : EJ.Feas g T z := ⟨fun e => (hopt.1.1.1 e).1,hopt.1.1.2⟩
  let vs := (Finset.univ : Finset V).toList
  let es := (Finset.univ : Finset E).toList
  obtain ⟨steps,J,hout,_,hj,hm,hcost,_⟩ :=
    RuntimeDirection.roundState_general_spec g v k T D regions l w z htEven lam hacyc hfree ht hl0
      hl hw vs es (by intro a; simp [vs]) (by intro e; simp [es]) hreg hz K
  exact ⟨J,by simp [optimize,ha,hout],hj,hm,fun p hp => hcost.trans (hopt.compare hl hw hp)⟩

theorem standalone_laminar_spec (K : RuntimeJoinInput.KBound) {opt : Solver} (hc : LaminarSolverCorrect opt)
    {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (T : Finset V) (D₀ : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (htEven : Even T.card)
    (lam : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hfree : Contraction.FreeInterior g regions.toFinset l)
    (ht : ∀ C ∈ regions.toFinset, Disjoint T C)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ regions.toFinset, 0 ≤ w C)
    (hreg : regions.Nodup) (hne : ∃ z, EJ.Feas g T z) :
    ∃ J, standalone K opt (RuntimeDirection.pack g v k T D₀ regions l w) = (true,mask k J) ∧
      Best g T l regions.toFinset w J ∧ Minimal g T J ∧
      ∀ z, EJ.Feas g T z → Model.score g l regions.toFinset w J ≤
        Interpolation.energy g l regions.toFinset w z := by
  let vs := (Finset.univ : Finset V).toList
  let es := (Finset.univ : Finset E).toList
  obtain ⟨D,hD,hacyc,hl0,hfree'⟩ :=
    RuntimeZeroForest.build_spec g v k regions l vs es (by intro a; simp [vs]) (by intro e; simp [es]) lam hfree
  obtain ⟨J,hraw,hj,hm,hcomp⟩ := optimize_laminar_general_spec K hc g v k T D regions l w htEven
    lam hfree hacyc hfree' ht hl0 hl hw hreg hne
  refine ⟨J,?_,⟨hj,?_⟩,hm,hcomp⟩
  · have hf : withForest (RuntimeDirection.pack g v k T D₀ regions l w) =
        RuntimeDirection.pack g v k T D regions l w := by
      unfold withForest
      change ((mask v T,(RuntimeZeroForest.build (RuntimeZeroForest.pack g v k regions l),(values k l,regions.map w))),
        (netPack g v k,regions.map (mask v))) = _
      rw [hD]
      rfl
    rwa [standalone,hf]
  · intro H hh
    have hz := Interpolation.admissible_ind hh
    exact hcomp (ind H) ⟨fun e => (hz.1 e).1,hz.2⟩

theorem runStandalone_laminar_spec (K : RuntimeJoinInput.KBound) {opt : Solver} (hc : LaminarSolverCorrect opt)
    {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (T : Finset V) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (htEven : Even T.card)
    (lam : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hfree : Contraction.FreeInterior g regions.toFinset l)
    (ht : ∀ C ∈ regions.toFinset, Disjoint T C)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ regions.toFinset, 0 ≤ w C)
    (hreg : regions.Nodup) (hne : ∃ z, EJ.Feas g T z) :
    ∃ J, runStandalone K opt (mask v T,((netPack g v k,regions.map (mask v)),(values k l,regions.map w))) =
      (true,mask k J) ∧ Best g T l regions.toFinset w J ∧ Minimal g T J ∧
      ∀ z, EJ.Feas g T z → Model.score g l regions.toFinset w J ≤
        Interpolation.energy g l regions.toFinset w z := by
  obtain ⟨J,hraw,hbest,hm,hcomp⟩ := standalone_laminar_spec K hc g v k T ∅ regions l w htEven
    lam hfree ht hl hw hreg hne
  refine ⟨J,?_,hbest,hm,hcomp⟩
  -- The temporary forest field is replaced before the optimizer runs.
  exact hraw


#print axioms standalone_laminar_spec
#print axioms runStandalone_laminar_spec
end PCTSP.RuntimeDiscountedOptimize

namespace PCTSP.RuntimeStrong
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model
theorem standalone_laminar_exact (K : RuntimeJoinInput.KBound) {opt : RuntimeDiscountedOptimize.Solver}
    (hc : RuntimeDiscountedOptimize.LaminarSolverCorrect opt) :
    Exact (RuntimeDiscountedOptimize.standalone K opt) := by
  intro V E _ _ _ _ n m g v k T D regions l w ht hr hR hconn hl hw hl0 hf
  obtain ⟨J,hraw,hbest,hm,_⟩ := RuntimeDiscountedOptimize.standalone_laminar_spec K hc g v k T D regions l w ht
    (fun A hA C hC => (hR C hC).2.2 A hA) hf (fun C hC => (hR C hC).2.1)
    hl hw hr ⟨fun _ => 1,connected_feasible g T hconn ht⟩
  exact ⟨J,hraw,hbest,hm⟩

theorem standalone_feasibility {F : FTInput → Weights}
    (hF : FTCorrect F) (tF : ComputableInPolyTime F ftInputEnc weightsEnc)
    (hO : RuntimeOracleLP.ExactSeparationFeasibility) :
    ∃ solve : Params → Result, Exact (run (reduce F) solve) ∧
      ComputableInPolyTime (run (reduce F) solve) paramsEnc resultEnc ∧
      (∃ d : ℕ, ComputableInOWithOutput (fun q : Compressed => solve q.1) compressedEnc resultEnc
        (fun q => (budget q.1+1)^d) (fun q => (budget q.1+1)^d)) := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  obtain ⟨opt,ht,hc⟩ := RuntimeDiscountedOptimize.exists_laminarSolver_from_feasibility hO
  let solve := RuntimeDiscountedOptimize.standalone K opt
  have hs := standalone_laminar_exact K hc
  have ts := RuntimeDiscountedOptimize.standalone_time K ht
  refine ⟨solve,?_,run_time tF ts,compressed_machine ts⟩
  intro V E _ _ _ _ n m g v k T D regions l w he hr hR hconn hl hw hl0 hf
  exact run_spec g v k T D regions l w hF hs he hr hR hconn hl hw hl0 hf


#print axioms standalone_laminar_exact
#print axioms standalone_feasibility
end PCTSP.RuntimeStrong
