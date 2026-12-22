module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import PCTSP.RuntimeOracleLatticeV11
public import PCTSP.RuntimeDiscountedStandaloneV10
public import Uniform.Frontier.Grid
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

@[expose] public section

/-! Specialization of exact lattice search to the discounted join epigraph.
The laminar/free-interior integrality theorem supplies a minimum on the
rational input cost lattice. A native binary search with polynomial-size
bounds therefore reduces the relevant optimizer to threshold feasibility,
without needing to compute or reconstruct a generic rational LP vertex. -/
namespace PCTSP.RuntimeDiscountedOptimize
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps RuntimeOracleLP
open RuntimeDiscountedSeparator
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def costScale (a : Params) : ℕ := WTAP.Frontier.scale ((weights a).1 ++ (weights a).2)

def costHigh (a : Params) : ℕ :=
  (Rat.floor ((costScale a : ℚ) * upperBound (weights a) (radius a))).toNat + 1

theorem costScale_time : ComputableInPolyTime costScale paramsEnc encNat :=
  binary_prod.comp ((map rat_den).comp ((listAppend encRat).comp weights_time))

theorem costHigh_time : ComputableInPolyTime costHigh paramsEnc encNat :=
  binary_add' (intBin_toNat.comp (rat_floor.comp (rat_mul'
    (rat_natCast.comp costScale_time) (upperBound_time.comp (weights_time.prod radius_time))))) (const 1)

/-- The promise on the costs implies positive common denominator. -/
theorem costScale_pos (a : Params) : 0 < costScale a := (WTAP.Frontier.scale_spec _).1

section Grid
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {n m : ℕ}
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "a" => RuntimeDirection.pack g v k T D U l w

/-- A nonnegative integral edge set has score on the common input grid. -/
theorem score_on_grid (J : Finset E) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) :
    ∃ j : ℕ, (costScale a : ℚ) * score g l U.toFinset w J = j := by
  have h := (WTAP.Frontier.scale_spec ((weights a).1 ++ (weights a).2)).2.2
  have he (e : E) : ∃ z : ℤ, (costScale a : ℚ) * l e = z := by
    apply h
    rw [weights_pack]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨k e,by simp⟩)
  have hs (C : Finset V) (hC : C ∈ U.toFinset) : ∃ z : ℤ, (costScale a : ℚ) * w C = z := by
    apply h
    rw [weights_pack]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨C,List.mem_toFinset.mp hC,rfl⟩)
  have hz : ∀ C, ∃ t : ℤ, (max (mass (ind J) (g.cut C) - 2) 0 : ℚ) = t := by
    intro C
    rw [mass_ind]
    by_cases h : (2:ℚ) ≤ (J ∩ g.cut C).card
    · refine ⟨((J ∩ g.cut C).card : ℤ)-2,?_⟩
      rw [max_eq_left (sub_nonneg.mpr h)]
      push_cast
      rfl
    · refine ⟨0,?_⟩
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
      simp
  classical
  have hc : ∃ z : ℤ, (costScale a : ℚ) * cost l (ind J) = z := by
    choose zz hzz using he
    refine ⟨∑ e ∈ J, zz e,?_⟩
    rw [cost_ind,Finset.mul_sum,Int.cast_sum]
    exact sum_congr rfl fun e _ => hzz e
  have ht : ∃ z : ℤ, (costScale a : ℚ) * (∑ C ∈ U.toFinset, w C * max (mass (ind J) (g.cut C)-2) 0) = z := by
    -- Work with the finite subtype to select witnesses only at listed regions.
    let cv : U.toFinset → ℤ := fun C => Classical.choose (hs C.val C.property)
    let tv : Finset V → ℤ := fun C => Classical.choose (hz C)
    refine ⟨∑ C ∈ U.toFinset.attach, cv C * tv C.val,?_⟩
    rw [Finset.mul_sum,← Finset.sum_attach (s:=U.toFinset),Int.cast_sum]
    apply sum_congr rfl
    intro C _
    rw [← mul_assoc,Int.cast_mul]
    exact congrArg₂ (· * ·) (Classical.choose_spec (hs C.val C.property)) (Classical.choose_spec (hz C.val))
  obtain ⟨i,hi⟩ := hc
  obtain ⟨j,hj⟩ := ht
  have hval : (costScale a : ℚ) * score g l U.toFinset w J = (i+j : ℤ) := by
    rw [score,mul_add,hi,hj,Int.cast_add]
  have h0 : 0 ≤ (costScale a : ℚ) * score g l U.toFinset w J := by
    apply mul_nonneg (Nat.cast_nonneg _)
    unfold score
    apply add_nonneg
    · rw [cost_ind]
      exact sum_nonneg fun e _ => hl e
    · exact sum_nonneg fun C hC => mul_nonneg (hw C hC) (le_max_right _ _)
  have hp : 0 ≤ i+j := by rw [hval] at h0; exact_mod_cast h0
  refine ⟨(i+j).toNat,?_⟩
  rw [hval,← Int.cast_natCast,Int.toNat_of_nonneg hp]

end Grid

/-- Actual laminar/free-interior minimum certificate; this is weaker than
`SolverCorrect`, which also requires correctness on arbitrary regions,
but covers every call in the manuscript. -/
def LaminarSolverCorrect (opt : Solver) : Prop :=
  ∀ {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
      {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (k : E ≃ Fin M)
      (T : Finset V) (D : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ),
    Even T.card →
    (∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C) →
    (∀ C ∈ regions.toFinset, Disjoint T C) → Contraction.FreeInterior g regions.toFinset l →
    (∀ e, 0 ≤ l e) → (∀ C ∈ regions.toFinset, 0 ≤ w C) →
    regions.Nodup → (∃ z, EJ.Feas g T z) →
    ∃ z s, opt (RuntimeDirection.pack g v k T D regions l w) = (true,(values k z,regions.map s)) ∧
      EpigraphV6.Optimal g T l regions.toFinset w z s

/-- The weaker generic threshold-feasibility theorem suffices for exact
optimization of the manuscript's laminar/free-interior epigraph. -/
theorem exists_laminarSolver_from_feasibility (h : ExactSeparationFeasibility) :
    ∃ opt : Solver, ComputableInPolyTime opt paramsEnc answerEnc ∧ LaminarSolverCorrect opt := by
  obtain ⟨C,d,hbits⟩ := rowBits
  obtain ⟨feas,htime,hfeas⟩ := h paramsEnc dims weights radius separateLinear (C * 30^d) d
    dims_time weights_time radius_time separateLinear_time
  refine ⟨latticeOptimize costScale costHigh feas,
    latticeOptimize_time costScale costHigh feas costScale_time costHigh_time htime,?_⟩
  intro V E _ _ _ _ n m g v k T D U l w ht lam hT hfree hl hw hU hne
  have hb : ∀ (z : E → ℚ) (s : Finset V → ℚ) (b : ℚ) row,
      separateLinear (pack g v k T D U l w z s b) = some row →
        (linearRowEnc row).length ≤ C * 30^d *
        ((paramsEnc (RuntimeDirection.pack g v k T D U l w)).length+(encRat b).length+1)^d := by
    intro z s b row hr
    refine (hbits g v k T D U l w z s b hU ht row hr).trans ?_
    have hs := param_size g v k T D U l w
    have hg : 4*(paramsEnc (RuntimeDirection.pack g v k T D U l w)).length+
        2*(encRat b).length+3*n+2*m+U.length+30 ≤
        30*((paramsEnc (RuntimeDirection.pack g v k T D U l w)).length+(encRat b).length+1) := by omega
    rw [mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg d)
  let a := RuntimeDirection.pack g v k T D U l w
  let F := RawFeasible g k T U
  have hg := oracle_good g v k T D U l w hb hU ht
  obtain ⟨z,hz⟩ := hne
  obtain ⟨J,hJ,_,hall⟩ := TwinStep.uniform lam hT hfree hl hw hz
  let s := EpigraphV6.slack g (ind J)
  let q := (values k (ind J),U.map s)
  have hq : F q := ⟨ind J,s,rfl,EpigraphV6.feasible_slack (Interpolation.admissible_ind hJ.1)⟩
  have hval : objective (weights a) q = score g l U.toFinset w J :=
    objective_weights g v k T D U l w (ind J) s hU
  obtain ⟨j,hj⟩ := score_on_grid g v k T D U l w J hl hw
  have hscale : 0 < (costScale a : ℚ) := by exact_mod_cast costScale_pos a
  have hqval : objective (weights a) q = (j:ℚ)/(costScale a:ℚ) := by
    rw [hval,eq_div_iff hscale.ne',mul_comm]
    exact hj
  have hbound := hg.2.2.1 q hq
  have hobj := objective_abs_le_upperBound hg.1 hbound.1 hbound.2.1 hbound.2.2
  have hle : (j:ℚ) ≤ (costScale a : ℚ) * upperBound (weights a) (radius a) := by
    have h := (le_abs_self _).trans hobj
    rw [hqval,div_le_iff₀ hscale] at h
    simpa [mul_comm] using h
  have hhigh : j < costHigh a := by
    have hflo : (j : ℤ) ≤ Rat.floor ((costScale a : ℚ) * upperBound (weights a) (radius a)) := by
      exact Int.le_floor.mpr (by exact_mod_cast hle)
    have hnon : 0 ≤ Rat.floor ((costScale a : ℚ) * upperBound (weights a) (radius a)) :=
      (Int.natCast_nonneg j).trans hflo
    have hflo' : j ≤ (Rat.floor ((costScale a : ℚ) * upperBound (weights a) (radius a))).toNat := by
      exact_mod_cast (show (j:ℤ) ≤ ((Rat.floor ((costScale a : ℚ) * upperBound (weights a) (radius a))).toNat : ℤ) by
        rw [Int.toNat_of_nonneg hnon]
        exact hflo)
    unfold costHigh
    omega
  have hmin : ∀ x, F x → objective (weights a) q ≤ objective (weights a) x := by
    rintro x ⟨p,t,rfl,hp⟩
    rw [hval,objective_weights g v k T D U l w p t hU]
    exact (hall p ⟨fun e => (hp.1.1 e).1,hp.1.2⟩).trans (EpigraphV6.energy_le hp hw)
  obtain ⟨q',hres,⟨z',s',rfl,hf⟩,hopt⟩ := latticeOptimize_spec costScale costHigh feas a
    (weights a) F (costScale_pos a) hhigh (hfeas a F hg) ⟨q,hq,hqval,hmin⟩
  refine ⟨z',s',hres,hf,?_⟩
  intro p t hp
  have hh := hopt (values k p,U.map t) ⟨p,t,rfl,hp⟩
  rwa [objective_weights g v k T D U l w z' s' hU,objective_weights g v k T D U l w p t hU] at hh

/-- The manuscript's LP-free consumer uses only the restricted promises,
so the weaker solver is sufficient to power the unchanged native rounder. -/
theorem optimize_laminar_correct (K : RuntimeJoinInput.KBound) {opt : Solver}
    (hc : LaminarSolverCorrect opt) : RuntimeLPFree.OptimizerCorrect (optimize K opt) := by
  intro V E _ _ _ _ N M g v k T regions l w R f htEven hfam hq ht hl0 hl hw hreg hne
  have lam : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C :=
    fun A hA C hC => f.laminar A (hfam hA) C (hfam hC)
  obtain ⟨z,s,ha,hopt⟩ := hc g v k T f.D regions l w htEven lam ht (f.free hfam hq hl0) hl hw hreg hne
  have hz : EJ.Feas g T z := ⟨fun e => (hopt.1.1.1 e).1,hopt.1.1.2⟩
  let vs := (Finset.univ : Finset V).toList
  let es := (Finset.univ : Finset E).toList
  obtain ⟨steps,J,hout,_,hj,hm,hcost,_⟩ := RuntimeDirection.roundState_spec g v k T regions l w f htEven
    hfam hq ht hl0 hl hw vs es (by intro a; simp [vs]) (by intro e; simp [es]) hreg K z hz
  exact ⟨J,by simp [optimize,ha,hout],hj,hm,fun p hp => hcost.trans (hopt.compare hl hw hp)⟩

/-- Replacement of the manuscript's generic optimizer premise by exact
threshold feasibility, using its proved integrality and native search. -/
theorem exists_lp_free_optimizer_from_feasibility (K : RuntimeJoinInput.KBound)
    (h : ExactSeparationFeasibility) :
    ∃ opt : RuntimeLPFree.Optimizer, RuntimeLPFree.OptimizerCorrect opt ∧
      ComputableInPolyTime opt paramsEnc RuntimeLPFree.joinEnc := by
  obtain ⟨opt,ht,hc⟩ := exists_laminarSolver_from_feasibility h
  exact ⟨optimize K opt,optimize_laminar_correct K hc,optimize_time K ht⟩

#print axioms score_on_grid
#print axioms exists_laminarSolver_from_feasibility
#print axioms exists_lp_free_optimizer_from_feasibility
end PCTSP.RuntimeDiscountedOptimize
