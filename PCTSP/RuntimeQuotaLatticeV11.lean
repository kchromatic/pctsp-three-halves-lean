module

public import PCTSP.RuntimeOracleEpigraphV11
public import PCTSP.RuntimeQuotaOptimizeV10

@[expose] public section

/-! Native lattice search for the supported positive even monotone quotas.
Unrestricted quota instances are not claimed to have integral optima. -/
namespace PCTSP.RuntimeDiscountedOptimize
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps RuntimeOracleLP
open RuntimeDiscountedSeparator
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
section Grid
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {n m : ℕ}
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "a" => RuntimeDirection.pack g v k T D U l w
theorem quotaEnergy_on_grid (q : Finset V → ℕ) (J : Finset E) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) :
    ∃ j : ℕ, (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => q C) (ind J) = j := by
  have h := (WTAP.Frontier.scale_spec ((weights a).1 ++ (weights a).2)).2.2
  have he (e : E) : ∃ z : ℤ, (costScale a : ℚ) * l e = z := by
    apply h
    rw [weights_pack]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨k e,by simp⟩)
  have hs (C : Finset V) (hC : C ∈ U.toFinset) : ∃ z : ℤ, (costScale a : ℚ) * w C = z := by
    apply h
    rw [weights_pack]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨C,List.mem_toFinset.mp hC,rfl⟩)
  have hz : ∀ C, ∃ t : ℤ, (max (mass (ind J) (g.cut C) - (q C : ℚ)) 0 : ℚ) = t := by
    intro C
    rw [mass_ind]
    by_cases h : (q C : ℚ) ≤ (J ∩ g.cut C).card
    · refine ⟨((J ∩ g.cut C).card : ℤ)-(q C : ℤ),?_⟩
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
  have ht : ∃ z : ℤ, (costScale a : ℚ) * (∑ C ∈ U.toFinset, w C * max (mass (ind J) (g.cut C)-(q C : ℚ)) 0) = z := by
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
  have hval : (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => q C) (ind J) = (i+j : ℤ) := by
    rw [Quota.energy,mul_add,hi,hj,Int.cast_add]
  have h0 : 0 ≤ (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => q C) (ind J) := by
    apply mul_nonneg (Nat.cast_nonneg _)
    unfold Quota.energy
    apply add_nonneg
    · rw [cost_ind]
      exact sum_nonneg fun e _ => hl e
    · exact sum_nonneg fun C hC => mul_nonneg (hw C hC) (le_max_right _ _)
  have hp : 0 ≤ i+j := by rw [hval] at h0; exact_mod_cast h0
  refine ⟨(i+j).toNat,?_⟩
  rw [hval,← Int.cast_natCast,Int.toNat_of_nonneg hp]

end Grid
#print axioms quotaEnergy_on_grid
end PCTSP.RuntimeDiscountedOptimize

namespace PCTSP.RuntimeQuotaSeparator
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps RuntimeOracleLP
open RuntimeDiscountedSeparator (Primal primalEnc LinearRow linearRowEnc accepts)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def costScale (a : Params) : ℕ := RuntimeDiscountedOptimize.costScale a.1
def costHigh (a : Params) : ℕ := RuntimeDiscountedOptimize.costHigh a.1

theorem costScale_time : ComputableInPolyTime costScale paramsEnc encNat :=
  RuntimeDiscountedOptimize.costScale_time.comp (fst _ _)
theorem costHigh_time : ComputableInPolyTime costHigh paramsEnc encNat :=
  RuntimeDiscountedOptimize.costHigh_time.comp (fst _ _)
theorem costScale_pos (a : Params) : 0 < costScale a := RuntimeDiscountedOptimize.costScale_pos a.1

/-- The positive even monotone quota case has an integral global
minimum, certified by the already verified quota rounding theorem. -/
theorem integral_minimum {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    (g : Graph V E) (T : Finset V) (U : Finset (Finset V)) (l : E → ℚ) (w : Finset V → ℚ) (Q : Finset V → ℕ)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hT : ∀ C ∈ U, Disjoint T C) (hfree : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → Q A ≤ Q C)
    (hp : ∀ C ∈ U, 0 < Q C) (hev : ∀ C ∈ U, Even (Q C))
    (hne : ∃ z, EJ.Feas g T z) :
    ∃ J : Finset E, Join g T J ∧ ∀ z, EJ.Feas g T z →
      Quota.energy g l U w (fun C => Q C) (ind J) ≤ Quota.energy g l U w (fun C => Q C) z := by
  classical
  let S : Finset (Finset E) := Finset.univ.filter (Join g T)
  obtain ⟨z,hz⟩ := hne
  obtain ⟨_,_,K,_,_,hK,_,_,_⟩ := Quota.rounding_even lam hT hfree hl hw mono hp hev hz
  have hS : S.Nonempty := ⟨K,by simp [S,hK]⟩
  obtain ⟨J,hJ,hmin⟩ := S.exists_min_image (fun J => Quota.energy g l U w (fun C => Q C) (ind J)) hS
  refine ⟨J,(mem_filter.mp hJ).2,?_⟩
  intro x hx
  obtain ⟨_,_,L,_,_,hL,_,hc,_⟩ := Quota.rounding_even lam hT hfree hl hw mono hp hev hx
  exact (hmin L (by simp [S,hL])).trans hc

def EvenSolverCorrect (opt : Solver) : Prop :=
  ∀ {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
      {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (k : E ≃ Fin M)
      (T : Finset V) (D : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ) (Q : Finset V → ℕ),
    Even T.card →
    (∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C) →
    (∀ C ∈ regions.toFinset, Disjoint T C) → Contraction.FreeInterior g regions.toFinset l →
    (∀ e, 0 ≤ l e) → (∀ C ∈ regions.toFinset, 0 ≤ w C) →
    (∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, C ⊆ A → Q A ≤ Q C) →
    (∀ C ∈ regions.toFinset, 0 < Q C) → (∀ C ∈ regions.toFinset, Even (Q C)) →
    regions.Nodup → (∃ z, EJ.Feas g T z) →
    ∃ z s, opt (RuntimeDirection.pack g v k T D regions l w,regions.map fun C => (Q C : ℚ)) = (true,(values k z,regions.map s)) ∧
      Feasible g T regions (fun C => Q C) z s ∧ ∀ z' s', Feasible g T regions (fun C => Q C) z' s' →
        EpigraphV6.val l regions.toFinset w z s ≤ EpigraphV6.val l regions.toFinset w z' s'

/-- The weaker generic threshold-feasibility theorem suffices for exact
optimization of the manuscript's laminar/free-interior epigraph. -/
theorem exists_evenSolver_from_feasibility (h : ExactSeparationFeasibility) :
    ∃ opt : Solver, ComputableInPolyTime opt paramsEnc answerEnc ∧ EvenSolverCorrect opt := by
  obtain ⟨C,d,hbits⟩ := rowBits
  obtain ⟨feas,htime,hfeas⟩ := h paramsEnc dims weights radius separateOracle (C * 60^d) d
    dims_time weights_time radius_time separateOracle_time
  refine ⟨latticeOptimize costScale costHigh feas,
    latticeOptimize_time costScale costHigh feas costScale_time costHigh_time htime,?_⟩
  intro V E _ _ _ _ n m g v k T D U l w Q ht lam hT hfree hl hw mono hp hev hU hne
  let Qr : Finset V → ℚ := fun C => Q C
  let a := (RuntimeDirection.pack g v k T D U l w,U.map Qr)
  let F := RawFeasible g k T U Qr
  have hQ : ∀ C ∈ U.toFinset, 0 ≤ Qr C := fun C _ => Nat.cast_nonneg _
  have hb : ∀ (z : E → ℚ) (s : Finset V → ℚ) (b : ℚ) row,
      separateLinear (pack g v k T D U l w Qr z s b) = some row →
        (linearRowEnc row).length ≤ C * 60^d *
        ((paramsEnc a).length+(encRat b).length+1)^d := by
    intro z s b row hr
    refine (hbits g v k T D U l w Qr z s b hU ht row hr).trans ?_
    have hs := param_size g v k T D U l w Qr
    have hg : 8*(paramsEnc a).length+
        4*(encRat b).length+3*n+2*m+U.length+60 ≤
        60*((paramsEnc a).length+(encRat b).length+1) := by change 8*(paramsEnc a).length+3*n+2*m+U.length+60 ≤ 60*((paramsEnc a).length+1) at hs; omega
    rw [mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg d)
  have hg := oracle_good g v k T D U l w Qr hb hU ht
  obtain ⟨J,hJ,hall⟩ := integral_minimum g T U.toFinset l w Q lam hT hfree hl hw mono hp hev hne
  let s := slack g Qr (ind J)
  let q := (values k (ind J),U.map s)
  have hq : F q := ⟨ind J,s,rfl,feasible_slack g T U Qr _ (Interpolation.admissible_ind hJ) hQ⟩
  have hval : objective (weights a) q = Quota.energy g l U.toFinset w Qr (ind J) :=
    objective_weights g v k T D U l w Qr (ind J) s hU
  obtain ⟨j,hj⟩ := RuntimeDiscountedOptimize.quotaEnergy_on_grid g v k T D U l w Q J hl hw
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
    change j < (Rat.floor ((costScale a : ℚ) * upperBound (weights a) (radius a))).toNat + 1
    omega
  have hmin : ∀ x, F x → objective (weights a) q ≤ objective (weights a) x := by
    rintro x ⟨p,t,rfl,hp⟩
    rw [hval,objective_weights g v k T D U l w Qr p t hU]
    apply (hall p ⟨fun e => (hp.1.1 e).1,hp.1.2⟩).trans
    unfold Quota.energy EpigraphV6.val
    apply add_le_add_right
    exact sum_le_sum fun C hC => mul_le_mul_of_nonneg_left
      (max_le (hp.2 C hC).2.2 (hp.2 C hC).1) (hw C hC)
  obtain ⟨q',hres,⟨z',s',rfl,hf⟩,hopt⟩ := latticeOptimize_spec costScale costHigh feas a
    (weights a) F (costScale_pos a) hhigh (hfeas a F hg) ⟨q,hq,hqval,hmin⟩
  refine ⟨z',s',hres,hf,?_⟩
  intro p t hp
  have hh := hopt (values k p,U.map t) ⟨p,t,rfl,hp⟩
  rwa [objective_weights g v k T D U l w Qr z' s' hU,objective_weights g v k T D U l w Qr p t hU] at hh

#print axioms integral_minimum
#print axioms exists_evenSolver_from_feasibility
end PCTSP.RuntimeQuotaSeparator
