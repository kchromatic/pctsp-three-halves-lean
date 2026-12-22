module

public import PCTSP.RuntimeOracleLPV10
public import PCTSP.RuntimeQuotaOracleBoundsV10
public import PCTSP.QuotaCompleteV6

@[expose] public section

/-! Conditional exact bounded quota-epigraph optimization via the same
general separation-to-optimization theorem used by the main manuscript. -/
namespace PCTSP.RuntimeQuotaSeparator
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps RuntimeOracleLP
open RuntimeDiscountedSeparator (Primal primalEnc LinearRow linearRowEnc accepts Row rowEnc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def dims (a : Params) : ℕ × ℕ := RuntimeDiscountedOptimize.dims a.1
def weights (a : Params) : Primal := RuntimeDiscountedOptimize.weights a.1
def radius (a : Params) : ℚ := RuntimeDiscountedOptimize.radius a.1
theorem dims_time : ComputableInPolyTime dims paramsEnc dimEnc :=
  RuntimeDiscountedOptimize.dims_time.comp (fst _ _)
theorem weights_time : ComputableInPolyTime weights paramsEnc primalEnc :=
  RuntimeDiscountedOptimize.weights_time.comp (fst _ _)
theorem radius_time : ComputableInPolyTime radius paramsEnc encRat :=
  RuntimeDiscountedOptimize.radius_time.comp (fst _ _)

def separateOracle (p : Params × (Primal × ℚ)) : Option LinearRow :=
  separateLinear ((p.1.1,p.2),p.1.2)
theorem separateOracle_time : ComputableInPolyTime separateOracle
    (encProd paramsEnc (encProd primalEnc encRat)) (encSilentOption linearRowEnc) := by
  let p := id' (encIn := encProd paramsEnc (encProd primalEnc encRat))
  exact separateLinear_time.comp ((p.fst'.fst'.prod p.snd').prod p.fst'.snd')

variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w Q : Finset V → ℚ)
local notation "a" => (RuntimeDirection.pack g v k T D U l w,U.map Q)

theorem dims_pack : dims a = (m,U.length) := RuntimeDiscountedOptimize.dims_pack g v k T D U l w
theorem weights_pack : weights a = (values k l,U.map w) := rfl
theorem radius_pack : radius a = (m:ℚ)+1 := RuntimeDiscountedOptimize.radius_pack g v k T D U l w

def RawFeasible (q : Primal) : Prop :=
  ∃ z s, q = (values k z,U.map s) ∧ Feasible g T U Q z s

theorem linearRow_lengths (z : E → ℚ) (s : Finset V → ℚ) (b : ℚ) (r : Row) :
    (linearRow (pack g v k T D U l w Q z s b) r).1.1.length = m ∧
    (linearRow (pack g v k T D U l w Q z s b) r).1.2.length = U.length := by
  have h := RuntimeDiscountedSeparator.linearRow_lengths g v k T D U l w z s b r
  cases r with
  | inl r => exact h
  | inr r =>
    rcases r with ⟨j,i⟩
    by_cases hj : j = 3 <;> simpa [linearRow,hj,pack] using h

def slack (z : E → ℚ) (C : Finset V) : ℚ := max (mass z (g.cut C)-Q C) 0
theorem feasible_slack (z : E → ℚ) (hz : Interpolation.admissible g T z)
    (hQ : ∀ C ∈ U.toFinset, 0 ≤ Q C) : Feasible g T U Q z (slack g Q z) := by
  refine ⟨hz,fun C hC => ⟨le_max_right _ _,?_,le_max_left _ _⟩⟩
  apply max_le _ (Nat.cast_nonneg _)
  have he := Quota.mass_unitbox (g := g) (fun e => (hz.1 e).2) C
  linarith [hQ C hC]

theorem objective_weights (z : E → ℚ) (s : Finset V → ℚ) (hU : U.Nodup) :
    RuntimeOracleLP.objective (weights a) (values k z,U.map s) = EpigraphV6.val l U.toFinset w z s :=
  RuntimeDiscountedSeparator.objective_pack g v k T D U l w z s 0 hU

theorem param_size :
    8*(paramsEnc a).length+3*n+2*m+U.length+60 ≤ 60*((paramsEnc a).length+1) := by
  have hs := RuntimeDiscountedOptimize.param_size g v k T D U l w
  change 4*(RuntimeDirection.paramsEnc (RuntimeDirection.pack g v k T D U l w)).length+3*n+2*m+U.length+30 ≤ 30*((RuntimeDirection.paramsEnc (RuntimeDirection.pack g v k T D U l w)).length+1) at hs
  have hh : (RuntimeDirection.paramsEnc (RuntimeDirection.pack g v k T D U l w)).length ≤ (paramsEnc a).length := by
    simp only [paramsEnc,length_encProd]
    omega
  omega

/-- The epigraph discharges all oracle promises of the general rational
optimizer: full coordinate shape, a finite bounding box, exact
separation, and coefficient widths independent of the query. -/
theorem oracle_good {C d : ℕ}
    (hbits : ∀ (z : E → ℚ) (s : Finset V → ℚ) (b : ℚ) row,
      separateLinear (pack g v k T D U l w Q z s b) = some row →
      (linearRowEnc row).length ≤ C * ((paramsEnc a).length + (encRat b).length + 1)^d)
    (hU : U.Nodup) (ht : Even T.card) :
    GoodOracle paramsEnc a separateOracle (dims a) (weights a) (radius a)
      (RawFeasible g k T U Q) C d := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [dims_pack g v k T D U l w Q,weights_pack g v k T D U l w Q]
    simp [Sized]
  · rw [radius_pack g v k T D U l w Q]
    positivity
  · rintro q ⟨z,s,rfl,hf⟩
    rw [dims_pack g v k T D U l w Q,radius_pack g v k T D U l w Q]
    refine ⟨by simp [Sized],?_,?_⟩
    · intro t h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      change |z (k.symm i)| ≤ (m : ℚ)+1
      rw [abs_of_nonneg (hf.1.1 _).1]
      have := (hf.1.1 (k.symm i)).2
      have hm : (0:ℚ) ≤ m := Nat.cast_nonneg _
      linarith
    · intro t h
      obtain ⟨C,hC,rfl⟩ := List.mem_map.mp h
      have h := hf.2 C (List.mem_toFinset.mpr hC)
      rw [Fintype.card_congr k,Fintype.card_fin] at h
      rw [abs_of_nonneg h.1]
      linarith [h.2.1]
  · intro q b hq
    obtain ⟨z,s,rfl⟩ := RuntimeDiscountedOptimize.points_pack g v k T D U l w q hq hU
    rcases separateLinear_spec g v k T D U l w Q z s b hU ht with h|h
    · left
      exact ⟨h.1,⟨z,s,rfl,h.2.1⟩,by rw [objective_weights g v k T D U l w Q z s hU]; exact h.2.2⟩
    · obtain ⟨row,hr,hn,hvalid⟩ := h
      right
      have hsized : Sized (dims a) row.1 := by
        let p := pack g v k T D U l w Q z s b
        change separateLinear p = some row at hr
        cases hh : separate p with
        | none => simp [separateLinear,hh] at hr
        | some r =>
          have he : linearRow p r = row := by simpa [separateLinear,hh] using hr
          rw [← he,dims_pack g v k T D U l w Q,Sized]
          exact linearRow_lengths g v k T D U l w Q z s b r
      refine ⟨row,hr,hsized,hn,?_,hbits z s b row hr⟩
      rintro q' ⟨z',s',rfl,hf⟩ hb
      exact hvalid z' s' hf (by rwa [objective_weights g v k T D U l w Q z' s' hU] at hb)


abbrev Solver := Params → Bool × Primal
abbrev answerEnc := encProd encBool primalEnc

def SolverCorrect (opt : Solver) : Prop :=
  ∀ {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
      {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (k : E ≃ Fin M)
      (T : Finset V) (D : Finset E) (U : List (Finset V))
      (l : E → ℚ) (w Q : Finset V → ℚ),
    Even T.card → (∀ C ∈ U.toFinset, 0 ≤ Q C) → U.Nodup →
    (∃ z, EJ.Feas g T z) →
    ∃ z s, opt (RuntimeDirection.pack g v k T D U l w,U.map Q) = (true,(values k z,U.map s)) ∧
      Feasible g T U Q z s ∧ ∀ z' s', Feasible g T U Q z' s' →
        EpigraphV6.val l U.toFinset w z s ≤ EpigraphV6.val l U.toFinset w z' s'

theorem exists_solver_from_oracle (h : ExactSeparationOptimization) :
    ∃ opt : Solver, ComputableInPolyTime opt paramsEnc answerEnc ∧ SolverCorrect opt := by
  obtain ⟨C,d,hbits⟩ := rowBits
  obtain ⟨opt,htime,hopt⟩ := h paramsEnc dims weights radius separateOracle (C * 60^d) d
    dims_time weights_time radius_time separateOracle_time
  refine ⟨opt,htime,?_⟩
  intro V E _ _ _ _ n m g v k T D U l w Q ht hQ hU hne
  have hb : ∀ (z : E → ℚ) (s : Finset V → ℚ) (b : ℚ) row,
      separateLinear (pack g v k T D U l w Q z s b) = some row →
        (linearRowEnc row).length ≤ C * 60^d *
        ((paramsEnc (RuntimeDirection.pack g v k T D U l w,U.map Q)).length+(encRat b).length+1)^d := by
    intro z s b row hr
    refine (hbits g v k T D U l w Q z s b hU ht row hr).trans ?_
    have hs := param_size g v k T D U l w Q
    have hg : 8*(paramsEnc (RuntimeDirection.pack g v k T D U l w,U.map Q)).length+
        4*(encRat b).length+3*n+2*m+U.length+60 ≤
        60*((paramsEnc (RuntimeDirection.pack g v k T D U l w,U.map Q)).length+(encRat b).length+1) := by omega
    rw [mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg d)
  have hg := oracle_good g v k T D U l w Q hb hU ht
  obtain ⟨z,hz⟩ := hne
  have hnonempty : ∃ q, RawFeasible g k T U Q q :=
    ⟨(values k (TwinStep.clip z),U.map (slack g Q (TwinStep.clip z))),_,_,rfl,
      feasible_slack g T U Q _ (TwinStep.clip_admissible hz) hQ⟩
  obtain ⟨q,hraw,⟨z,s,rfl,hf⟩,hmin⟩ := hopt _ _ hg hnonempty
  refine ⟨z,s,hraw,hf,?_⟩
  intro z' s' hf'
  have hh := hmin (values k z',U.map s') ⟨z',s',rfl,hf'⟩
  rwa [objective_weights g v k T D U l w Q z s hU,objective_weights g v k T D U l w Q z' s' hU] at hh


#print axioms exists_solver_from_oracle
end PCTSP.RuntimeQuotaSeparator
