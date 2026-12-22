module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeDiscountedOptimizeV10
public import PCTSP.RuntimeDiscountedOracleBoundsV10

@[expose] public section

/-! Explicit remaining general rational optimization premise. This is
a promise-polynomial-time optimization scheme over bounded rational
polyhedra accessed by exact separating rows, not an asserted theorem
or a graph-specific optimization black box. The two vector blocks are
merely an encoding convention. -/
namespace PCTSP.RuntimeOracleLP
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDiscountedSeparator (Primal primalEnc LinearRow linearRowEnc accepts)
abbrev dimEnc := encProd encUnary encUnary

def Sized (dim : ℕ × ℕ) (q : Primal) : Prop := q.1.length = dim.1 ∧ q.2.length = dim.2
def objective (c q : Primal) : ℚ := ratDot c.1 q.1 + ratDot c.2 q.2

def GoodOracle {A : Type} (ea : A ↪ List Bool) (a : A)
    (sep : A × (Primal × ℚ) → Option LinearRow)
    (dim : ℕ × ℕ) (c : Primal) (R : ℚ) (F : Primal → Prop)
    (C d : ℕ) : Prop :=
  Sized dim c ∧ 0 < R ∧
  (∀ q, F q → Sized dim q ∧ (∀ t ∈ q.1, |t| ≤ R) ∧ (∀ t ∈ q.2, |t| ≤ R)) ∧
  (∀ q b, Sized dim q →
    (sep (a,(q,b)) = none ∧ F q ∧ objective c q ≤ b) ∨
    (∃ row, sep (a,(q,b)) = some row ∧ Sized dim row.1 ∧ ¬ accepts row q ∧
      (∀ q', F q' → objective c q' ≤ b → accepts row q') ∧
      (linearRowEnc row).length ≤ C * ((ea a).length + (encRat b).length + 1)^d))

/-- The only unproved computational principle here: exact optimization
using a polynomial-time rational coefficient separation oracle, with
polynomial facet width and an explicit bounding box. The promise
permits arbitrary (even noncomputable) semantic feasible predicates;
the algorithm sees only encoded parameters and its native separator. -/
def ExactSeparationOptimization : Prop :=
  ∀ {A : Type} (ea : A ↪ List Bool)
    (dims : A → ℕ × ℕ) (weights : A → Primal) (radius : A → ℚ)
    (sep : A × (Primal × ℚ) → Option LinearRow) (C d : ℕ),
    ComputableInPolyTime dims ea dimEnc →
    ComputableInPolyTime weights ea primalEnc →
    ComputableInPolyTime radius ea encRat →
    ComputableInPolyTime sep (encProd ea (encProd primalEnc encRat)) (encSilentOption linearRowEnc) →
    ∃ opt : A → Bool × Primal,
      ComputableInPolyTime opt ea (encProd encBool primalEnc) ∧
      ∀ a F, GoodOracle ea a sep (dims a) (weights a) (radius a) F C d →
        (∃ q, F q) →
        ∃ q, opt a = (true,q) ∧ F q ∧ ∀ x, F x → objective (weights a) q ≤ objective (weights a) x

end PCTSP.RuntimeOracleLP

namespace PCTSP.RuntimeDiscountedOptimize
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
open RuntimeOracleLP
open RuntimeDiscountedSeparator
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def dims (a : Params) : ℕ × ℕ := (a.2.1.2.length,a.2.2.length)
def weights (a : Params) : Primal := a.1.2.2
def radius (a : Params) : ℚ := (a.2.1.2.length : ℚ)+1

theorem dims_time : ComputableInPolyTime dims paramsEnc dimEnc :=
  ((length_list edgeEnc).comp (id' (encIn := paramsEnc)).snd'.fst'.snd').prod
    ((length_list maskEnc).comp (id' (encIn := paramsEnc)).snd'.snd')
theorem weights_time : ComputableInPolyTime weights paramsEnc primalEnc :=
  (id' (encIn := paramsEnc)).fst'.snd'.snd'
theorem radius_time : ComputableInPolyTime radius paramsEnc encRat :=
  rat_add' ((rat_natCast.comp unary_to_binary).comp dims_time.fst') (const 1)

variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "a" => RuntimeDirection.pack g v k T D U l w

theorem dims_pack : dims a = (m,U.length) := by simp [dims,RuntimeDirection.pack]
theorem weights_pack : weights a = (values k l,U.map w) := rfl
theorem radius_pack : radius a = (m:ℚ)+1 := by simp [radius,RuntimeDirection.pack]

def RawFeasible (q : Primal) : Prop :=
  ∃ z s, q = (values k z,U.map s) ∧ EpigraphV6.Feasible g T U.toFinset z s

theorem points_pack (q : Primal) (hq : Sized (dims a) q) (hU : U.Nodup) :
    ∃ (z : E → ℚ) (s : Finset V → ℚ), q = (values k z,U.map s) := by
  rw [dims_pack] at hq
  let z := fun e => q.1.getD (k e).val 0
  let s := fun S => q.2.getD (U.idxOf S) 0
  refine ⟨z,s,Prod.ext ?_ ?_⟩
  · apply List.ext_getElem
    · simpa using hq.1
    · intro i hi hj
      simp only [values,RuntimeActiveData.costList,List.getElem_ofFn,z,Function.comp_apply,k.apply_symm_apply]
      rw [List.getD_eq_getElem _ _ hi]
  · apply List.ext_getElem
    · simpa using hq.2
    · intro i hi hj
      simp only [List.getElem_map,s,hU.idxOf_getElem]
      rw [List.getD_eq_getElem _ _ hi]

theorem objective_weights (z : E → ℚ) (s : Finset V → ℚ) (hU : U.Nodup) :
    RuntimeOracleLP.objective (weights a) (values k z,U.map s) = EpigraphV6.val l U.toFinset w z s :=
  objective_pack g v k T D U l w z s 0 hU

theorem param_size :
    4*(paramsEnc a).length+3*n+2*m+U.length+30 ≤ 30*((paramsEnc a).length+1) := by
  have hn : n ≤ (paramsEnc a).length := by
    have hh := RuntimePrune.mask_length_enc (mask v T)
    simp only [mask_length] at hh
    simp [paramsEnc,RuntimeDirection.paramsEnc,RuntimeDirection.auxEnc,RuntimeDirection.graphDataEnc,
      RuntimeDirection.pack]
    omega
  have hm : m ≤ (paramsEnc a).length := by
    have hh := RuntimePrune.mask_length_enc (mask k D)
    simp only [mask_length] at hh
    simp [paramsEnc,RuntimeDirection.paramsEnc,RuntimeDirection.auxEnc,RuntimeDirection.graphDataEnc,
      RuntimeDirection.pack]
    omega
  have hu : U.length ≤ (paramsEnc a).length := by
    have hh := length_le_length_encList maskEnc (U.map (mask v))
    simp only [List.length_map] at hh
    simp [paramsEnc,RuntimeDirection.paramsEnc,RuntimeDirection.auxEnc,RuntimeDirection.graphDataEnc,
      RuntimeDirection.pack]
    omega
  omega

/-- The epigraph discharges all oracle promises of the general rational
optimizer: full coordinate shape, a finite bounding box, exact
separation, and coefficient widths independent of the query. -/
theorem oracle_good {C d : ℕ}
    (hbits : ∀ (z : E → ℚ) (s : Finset V → ℚ) (b : ℚ) row,
      separateLinear (pack g v k T D U l w z s b) = some row →
      (linearRowEnc row).length ≤ C * ((paramsEnc a).length + (encRat b).length + 1)^d)
    (hU : U.Nodup) (ht : Even T.card) :
    GoodOracle paramsEnc a separateLinear (dims a) (weights a) (radius a)
      (RawFeasible g k T U) C d := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [dims_pack,weights_pack]
    simp [Sized]
  · rw [radius_pack]
    positivity
  · rintro q ⟨z,s,rfl,hf⟩
    rw [dims_pack,radius_pack]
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
    obtain ⟨z,s,rfl⟩ := points_pack g v k T D U l w q hq hU
    rcases separateLinear_spec g v k T D U l w z s b hU ht with h|h
    · left
      exact ⟨h.1,⟨z,s,rfl,h.2.1⟩,by rw [objective_weights g v k T D U l w z s hU]; exact h.2.2⟩
    · obtain ⟨row,hr,hn,hvalid⟩ := h
      right
      have hsized : Sized (dims a) row.1 := by
        let p := pack g v k T D U l w z s b
        change separateLinear p = some row at hr
        cases hh : separate p with
        | none => simp [separateLinear,hh] at hr
        | some r =>
          have he : linearRow p r = row := by simpa [separateLinear,hh] using hr
          rw [← he,dims_pack,Sized]
          exact linearRow_lengths g v k T D U l w z s b r
      refine ⟨row,hr,hsized,hn,?_,hbits z s b row hr⟩
      rintro q' ⟨z',s',rfl,hf⟩ hb
      exact hvalid z' s' hf (by rwa [objective_weights g v k T D U l w z' s' hU] at hb)

/-- Reduces the manuscript epigraph optimization requirement to the
single reusable exact rational separation-to-optimization theorem.
No graph-specific oracle optimality assumption remains in this
conditional statement. -/
theorem exists_solver_from_oracle (h : ExactSeparationOptimization) :
    ∃ opt : Solver, ComputableInPolyTime opt paramsEnc answerEnc ∧ SolverCorrect opt := by
  obtain ⟨C,d,hbits⟩ := rowBits
  obtain ⟨opt,htime,hopt⟩ := h paramsEnc dims weights radius separateLinear (C * 30^d) d
    dims_time weights_time radius_time separateLinear_time
  refine ⟨opt,htime,?_⟩
  intro V E _ _ _ _ n m g v k T D U l w ht hl hw hU hne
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
  have hg := oracle_good g v k T D U l w hb hU ht
  obtain ⟨z,hz⟩ := hne
  have hnonempty : ∃ q, RawFeasible g k T U q :=
    ⟨(values k (TwinStep.clip z),U.map (EpigraphV6.slack g (TwinStep.clip z))),_,_,rfl,
      EpigraphV6.feasible_slack (TwinStep.clip_admissible hz)⟩
  obtain ⟨q,hraw,⟨z,s,rfl,hf⟩,hmin⟩ := hopt _ _ hg hnonempty
  refine ⟨z,s,hraw,hf,?_⟩
  intro z' s' hf'
  have hh := hmin (values k z',U.map s') ⟨z',s',rfl,hf'⟩
  rwa [objective_weights g v k T D U l w z s hU,objective_weights g v k T D U l w z' s' hU] at hh

#print axioms exists_solver_from_oracle
end PCTSP.RuntimeDiscountedOptimize
