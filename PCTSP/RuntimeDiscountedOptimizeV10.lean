module

public import PCTSP.RuntimeDiscountedSeparatorSpecV10
public import PCTSP.RuntimeDiscountedDirectionV10
public import PCTSP.RuntimeLPFreeSpecV10

@[expose] public section

/-! Interface and refinement for exact discounted optimization. The only
external operation is an exact rational optimizer for the bounded
epigraph LP, presented through its native separator. All subsequent
rounding, pruning and manuscript Algorithm 1 operations are executable
and have machine-time proofs. -/
namespace PCTSP.RuntimeDiscountedOptimize
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

abbrev Solver := RuntimeDirection.Params → Bool × RuntimeDiscountedSeparator.Primal
abbrev answerEnc := encProd encBool RuntimeDiscountedSeparator.primalEnc

/-- Exact optimum contract of the rational epigraph. This is a separate
optimization interface, not a purported implementation of ellipsoid
optimization. No external feasible point is included in the input. -/
def SolverCorrect (opt : Solver) : Prop :=
  ∀ {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
      {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (k : E ≃ Fin M)
      (T : Finset V) (D : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ),
    Even T.card → (∀ e, 0 ≤ l e) → (∀ C ∈ regions.toFinset, 0 ≤ w C) →
    regions.Nodup → (∃ z, EJ.Feas g T z) →
    ∃ z s, opt (RuntimeDirection.pack g v k T D regions l w) = (true,(values k z,regions.map s)) ∧
      EpigraphV6.Optimal g T l regions.toFinset w z s

/-- Invoke the exact rational optimizer and run the native interpolation
loop on its edge vector. The slack vector is only needed to establish
optimality and is not passed to interpolation. -/
def optimize (K : RuntimeJoinInput.KBound) (opt : Solver) : RuntimeLPFree.Optimizer :=
  fun p =>
    let ans := opt p
    if ans.1 then (RuntimeDirection.roundState K (p,ans.2.1)).2 else (false,[])

theorem optimize_time (K : RuntimeJoinInput.KBound) {opt : Solver}
    (ht : ComputableInPolyTime opt RuntimeDirection.paramsEnc answerEnc) :
    ComputableInPolyTime (optimize K opt) RuntimeDirection.paramsEnc RuntimeLPFree.joinEnc :=
  ht.fst'.ite
    ((RuntimeDirection.roundState_time K).snd'.comp (id'.prod ht.snd'.fst'))
    (const (false,[]))

/-- Uniform standalone optimality with arbitrary laminar regions and a
compatible zero forest. The bound is against every unclipped feasible
fractional join, not just against the optimum or integral competitors. -/
theorem optimize_general_spec (K : RuntimeJoinInput.KBound) {opt : Solver} (hc : SolverCorrect opt)
    {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (k : E ≃ Fin M)
    (T : Finset V) (D : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (htEven : Even T.card)
    (lam : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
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
  obtain ⟨z,s,ha,hopt⟩ := hc g v k T D regions l w htEven hl hw hreg hne
  have hz : EJ.Feas g T z := ⟨fun e => (hopt.1.1.1 e).1,hopt.1.1.2⟩
  let vs := (Finset.univ : Finset V).toList
  let es := (Finset.univ : Finset E).toList
  obtain ⟨steps,J,hout,_,hj,hm,hcost,_⟩ :=
    RuntimeDirection.roundState_general_spec g v k T D regions l w z htEven lam hacyc hfree ht hl0
      hl hw vs es (by intro a; simp [vs]) (by intro e; simp [es]) hreg hz K
  exact ⟨J,by simp [optimize,ha,hout],hj,hm,fun p hp => hcost.trans (hopt.compare hl hw hp)⟩

/-- Adapter to the native LP-free PCTSP pipeline. -/
theorem optimize_correct (K : RuntimeJoinInput.KBound) {opt : Solver} (hc : SolverCorrect opt) :
    RuntimeLPFree.OptimizerCorrect (optimize K opt) := by
  intro V E _ _ _ _ N M g v k T regions l w R f htEven hfam hq ht hl0 hl hw hreg hne
  obtain ⟨z,s,ha,hopt⟩ := hc g v k T f.D regions l w htEven hl hw hreg hne
  have hz : EJ.Feas g T z := ⟨fun e => (hopt.1.1.1 e).1,hopt.1.1.2⟩
  let vs := (Finset.univ : Finset V).toList
  let es := (Finset.univ : Finset E).toList
  obtain ⟨steps,J,hout,_,hj,hm,hcost,_⟩ :=
    RuntimeDirection.roundState_spec g v k T regions l w f htEven hfam hq ht hl0 hl hw
      vs es (by intro a; simp [vs]) (by intro e; simp [es]) hreg K z hz
  exact ⟨J,by simp [optimize,ha,hout],hj,hm,fun p hp => hcost.trans (hopt.compare hl hw hp)⟩

#print axioms optimize_time
#print axioms optimize_general_spec
#print axioms optimize_correct
end PCTSP.RuntimeDiscountedOptimize
