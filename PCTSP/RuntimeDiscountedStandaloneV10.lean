module

public import PCTSP.RuntimeOracleLPV10
public import PCTSP.RuntimeZeroForestSpecV10

@[expose] public section

/-! Full standalone discounted optimization reduction; the native zero
forest compiler converts arbitrary free laminar interiors into the
compatible forest expected by the interpolation machine. -/
namespace PCTSP.RuntimeDiscountedOptimize
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
open RuntimeDiscountedSeparator (Params paramsEnc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def forestInput (a : Params) : RuntimeZeroForest.Input := (a.2.1,(a.2.2,a.1.2.2.1))

def withForest (a : Params) : Params :=
  ((a.1.1,(RuntimeZeroForest.build (forestInput a),a.1.2.2)),a.2)

def standalone (K : RuntimeJoinInput.KBound) (opt : Solver) (a : Params) : Bool × Mask :=
  optimize K opt (withForest a)

theorem forestInput_time : ComputableInPolyTime forestInput paramsEnc RuntimeZeroForest.inputEnc := by
  let a := id' (encIn := paramsEnc)
  exact a.snd'.fst'.prod (a.snd'.snd'.prod a.fst'.snd'.snd'.fst')

theorem withForest_time : ComputableInPolyTime withForest paramsEnc paramsEnc := by
  let a := id' (encIn := paramsEnc)
  exact (a.fst'.fst'.prod ((RuntimeZeroForest.build_time.comp forestInput_time).prod a.fst'.snd'.snd')).prod a.snd'

theorem standalone_time (K : RuntimeJoinInput.KBound) {opt : Solver}
    (ht : ComputableInPolyTime opt paramsEnc answerEnc) :
    ComputableInPolyTime (standalone K opt) paramsEnc RuntimeLPFree.joinEnc :=
  (optimize_time K ht).comp withForest_time

theorem standalone_spec (K : RuntimeJoinInput.KBound) {opt : Solver} (hc : SolverCorrect opt)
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
  obtain ⟨J,hraw,hj,hm,hcomp⟩ := optimize_general_spec K hc g v k T D regions l w htEven
    lam hacyc hfree' ht hl0 hl hw hreg hne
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

abbrev StandaloneInput := Mask × (RuntimeDirection.GraphData × (List ℚ × List ℚ))
abbrev standaloneInputEnc := encProd maskEnc (encProd RuntimeDirection.graphDataEnc ratPairEnc)

/-- Public standalone input omits the compatible forest entirely. -/
def standaloneInput (p : StandaloneInput) : Params :=
  ((p.1,([],p.2.2)),p.2.1)

def runStandalone (K : RuntimeJoinInput.KBound) (opt : Solver) (p : StandaloneInput) : Bool × Mask :=
  standalone K opt (standaloneInput p)

theorem runStandalone_time (K : RuntimeJoinInput.KBound) {opt : Solver}
    (ht : ComputableInPolyTime opt paramsEnc answerEnc) :
    ComputableInPolyTime (runStandalone K opt) standaloneInputEnc RuntimeLPFree.joinEnc := by
  let a := id' (encIn := standaloneInputEnc)
  exact (standalone_time K ht).comp ((a.fst'.prod ((const (encOut := maskEnc) []).prod a.snd'.snd')).prod a.snd'.fst')

theorem runStandalone_spec (K : RuntimeJoinInput.KBound) {opt : Solver} (hc : SolverCorrect opt)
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
  obtain ⟨J,hraw,hbest,hm,hcomp⟩ := standalone_spec K hc g v k T ∅ regions l w htEven
    lam hfree ht hl hw hreg hne
  refine ⟨J,?_,hbest,hm,hcomp⟩
  -- The temporary forest field is replaced before the optimizer runs.
  exact hraw

/-- All native LP-free approximation machinery is composed with the
generic rational separation-to-optimization premise. -/
theorem exists_lp_free_optimizer (K : RuntimeJoinInput.KBound)
    (h : RuntimeOracleLP.ExactSeparationOptimization) :
    ∃ opt : RuntimeLPFree.Optimizer, RuntimeLPFree.OptimizerCorrect opt ∧
      ComputableInPolyTime opt paramsEnc RuntimeLPFree.joinEnc := by
  obtain ⟨opt,ht,hc⟩ := exists_solver_from_oracle h
  exact ⟨optimize K opt,optimize_correct K hc,optimize_time K ht⟩

#print axioms runStandalone_spec
#print axioms runStandalone_time
#print axioms exists_lp_free_optimizer
#print axioms standalone_time
#print axioms standalone_spec
end PCTSP.RuntimeDiscountedOptimize
