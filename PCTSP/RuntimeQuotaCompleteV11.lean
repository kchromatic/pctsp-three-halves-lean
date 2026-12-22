module

public import PCTSP.RuntimeQuotaDirectionV11
public import PCTSP.RuntimeQuotaLatticeV11
public import PCTSP.RuntimeDiscountedStandaloneV10

@[expose] public section

/-! Composition for the arbitrary monotone even-quota appendix:
zero-forest construction, lattice-valued epigraph optimum and the
quota-specific interpolation and restoration machine. -/
namespace PCTSP.RuntimeQuotaSeparator
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
open RuntimeQuotaDirection (CapInput capInputEnc)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

def optimize (capSolve : CapInput → Mask) (opt : Solver) (a : Params) : Bool × Mask :=
  let ans := opt a
  let b := RuntimeDiscountedOptimize.withForest a.1
  if ans.1 then (RuntimeQuotaDirection.roundState capSolve (((b.1,a.2),b.2),ans.2.1)).2
    else (false,[])

theorem optimize_time {capSolve : CapInput → Mask} (htcap : ComputableInPolyTime capSolve capInputEnc maskEnc)
    {opt : Solver} (htopt : ComputableInPolyTime opt paramsEnc answerEnc) :
    ComputableInPolyTime (optimize capSolve opt) paramsEnc RuntimeLPFree.joinEnc := by
  let a := id' (encIn := paramsEnc)
  let b := RuntimeDiscountedOptimize.withForest_time.comp a.fst'
  exact htopt.fst'.ite
    ((RuntimeQuotaDirection.roundState_time htcap).snd'.comp
      (((b.fst'.prod a.snd').prod b.snd').prod htopt.snd'.fst'))
    (const (false,[]))

theorem optimize_spec {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (T : Finset V) (D₀ : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (q : Finset V → ℕ)
    (htEven : Even T.card)
    (lam : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hfree : Contraction.FreeInterior g regions.toFinset l)
    (ht : ∀ C ∈ regions.toFinset, Disjoint T C)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ regions.toFinset, 0 ≤ w C)
    (hreg : regions.Nodup) (hne : ∃ z, EJ.Feas g T z)
    (mono : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, C ⊆ A → q A ≤ q C)
    (hp : ∀ C ∈ regions.toFinset, 0 < q C) (hev : ∀ C ∈ regions.toFinset, Even (q C))
    {capSolve : CapInput → Mask} (hc : RuntimeQuotaDirection.CapCorrect g v k capSolve)
    {opt : Solver} (ho : EvenSolverCorrect opt) :
    ∃ J, optimize capSolve opt (RuntimeDirection.pack g v k T D₀ regions l w,regions.map (fun C => (q C : ℚ))) =
        (true,mask k J) ∧ Join g T J ∧ Minimal g T J ∧
      ∀ z, EJ.Feas g T z →
        Quota.energy g l regions.toFinset w (fun C => q C) (ind J) ≤
          Quota.energy g l regions.toFinset w (fun C => q C) z := by
  let vs := (Finset.univ : Finset V).toList
  let es := (Finset.univ : Finset E).toList
  obtain ⟨D,hD,hacyc,hl0,hfree'⟩ :=
    RuntimeZeroForest.build_spec g v k regions l vs es (by intro a; simp [vs]) (by intro e; simp [es]) lam hfree
  obtain ⟨z,s,ha,hf,hopt⟩ := ho g v k T D₀ regions l w q htEven lam ht hfree hl hw mono hp hev hreg hne
  have hz : EJ.Feas g T z := ⟨fun e => (hf.1.1 e).1,hf.1.2⟩
  obtain ⟨steps,J,hout,_,hj,hm,hcost,_⟩ :=
    RuntimeQuotaDirection.roundState_spec g v k T D regions l w q z htEven lam hacyc hfree' ht hl0
      hl hw vs es (by intro a; simp [vs]) (by intro e; simp [es]) hreg hz mono hp hev capSolve hc
  refine ⟨J,?_,hj,hm,?_⟩
  · have hb : RuntimeDiscountedOptimize.withForest (RuntimeDirection.pack g v k T D₀ regions l w) =
        RuntimeDirection.pack g v k T D regions l w := by
      unfold RuntimeDiscountedOptimize.withForest
      change ((mask v T,(RuntimeZeroForest.build (RuntimeZeroForest.pack g v k regions l),(values k l,regions.map w))),
        (netPack g v k,regions.map (mask v))) = _
      rw [hD]
      rfl
    unfold optimize
    rw [ha,hb]
    change (RuntimeQuotaDirection.roundState capSolve
      (RuntimeQuotaDirection.pack g v k T D regions l w q, values k z)).2 = _
    rw [hout]
  · intro p hfeas
    apply hcost.trans
    have hupper : Quota.energy g l regions.toFinset w (fun C => q C) z ≤ EpigraphV6.val l regions.toFinset w z s := by
      unfold Quota.energy EpigraphV6.val
      apply add_le_add_right
      exact sum_le_sum fun C hC => mul_le_mul_of_nonneg_left
        (max_le (hf.2 C hC).2.2 (hf.2 C hC).1) (hw C hC)
    have hopt' := hopt (TwinStep.clip p) (slack g (fun C => q C) (TwinStep.clip p))
      (feasible_slack g T regions (fun C => q C) _ (TwinStep.clip_admissible hfeas)
        (fun C _ => Nat.cast_nonneg _))
    exact hupper.trans (hopt'.trans (Quota.energy_mono hl hw (fun e => min_le_left _ _)))

#print axioms optimize_time
#print axioms optimize_spec
end PCTSP.RuntimeQuotaSeparator
