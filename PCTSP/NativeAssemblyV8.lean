module

public import Mathlib.Data.List.GetD
public import PCTSP.ExecutableAssemblyV8
public import PCTSP.RuntimeLPGraphAutoV8
public import PCTSP.RuntimeCompactJoinV8

@[expose] public section

namespace PCTSP.NativeAssemblyV8
open Finset Model ExecutableAssemblyV8

def enumEquiv {A : Type} [DecidableEq A] (l : List A) (hn : l.Nodup)
    (hc : ∀ a, a ∈ l) : A ≃ Fin l.length where
  toFun a := ⟨l.idxOf a, List.idxOf_lt_length_iff.mpr (hc a)⟩
  invFun i := l.get i
  left_inv a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hc a))
  right_inv i := Fin.ext (List.get_idxOf hn i)

section Compact
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def vertexKey (vs : List V) {B : Finset (Finset V)} (v : AuxV B) : List ℕ :=
  v.val.2.toNat :: regionKey vs v.val.1

theorem vertexKey_inj (vs : List V) (hv : ∀ v, v ∈ vs) (B : Finset (Finset V)) :
    Function.Injective (vertexKey (B := B) vs) := by
  intro a b hab
  simp only [vertexKey,List.cons.injEq] at hab
  apply Subtype.ext
  apply Prod.ext
  · exact regionKey_inj vs hv hab.2
  · have h := hab.1
    cases ha : a.val.2 <;> cases hb : b.val.2 <;> simp [Bool.toNat,ha,hb] at h ⊢

def compactVData (vs : List V) (hv : ∀ v, v ∈ vs) (B : Finset (Finset V)) :
    {l : List (AuxV B) // l.Nodup ∧ ∀ e, e ∈ l} := by
  let r := fun a b : AuxV B => vertexKey vs a ≤ vertexKey vs b
  letI : IsTrans (AuxV B) r := ⟨fun _ _ _ a b => le_trans a b⟩
  letI : Std.Antisymm r := ⟨fun _ _ a b => vertexKey_inj vs hv B (le_antisymm a b)⟩
  letI : Std.Total r := ⟨fun a b => le_total (vertexKey vs a) (vertexKey vs b)⟩
  exact ⟨univ.sort r,sort_nodup _ r,fun _ => (mem_sort r).mpr (mem_univ _)⟩

def compactVOrder (vs : List V) (hv : ∀ v, v ∈ vs) (B : Finset (Finset V)) :
    List (AuxV B) := (compactVData vs hv B).val

theorem compactVOrder_spec (vs : List V) (hv : ∀ v, v ∈ vs) (B : Finset (Finset V)) :
    (compactVOrder vs hv B).Nodup ∧ ∀ e, e ∈ compactVOrder vs hv B :=
  (compactVData vs hv B).property

def vertexLab (vs : List V) (hv : ∀ v, v ∈ vs) (B : Finset (Finset V)) :
    AuxV B ≃ Fin (compactVOrder vs hv B).length :=
  enumEquiv _ (compactVOrder_spec vs hv B).1 (compactVOrder_spec vs hv B).2

def edgeLab (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (B : Finset (Finset V)) : AuxE (E := E) B ≃ Fin (compactOrder vs es hv he B).length :=
  enumEquiv _ (compactOrder_spec vs es hv he B).1 (compactOrder_spec vs es hv he B).2

end Compact

open CompactLPSolverV8 CompactLPSolverV8.GraphTape CompactRootFlowV7

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Computed graph IDs, in the provided complete order. -/
def graphID {A : Type} [DecidableEq A] (l : List A) (a : A) : ℕ := l.idxOf a

theorem graphID_inj {A : Type} [DecidableEq A] (l : List A)
    (h : ∀ a, a ∈ l) : Function.Injective (graphID l) :=
  fun a _b he => (List.idxOf_inj (h a)).mp he

/-- Graph tape through native affine LP implementation, including automatic
binary width selection and extraction of the primal coordinate vectors. -/
def lpSolve (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (vs : List V) (es : List E) : Bool × List ℚ × List ℚ :=
  solveGraphPrimal (encodeBareGraph g r c π (graphID vs) (graphID es) vs es)

def lpX (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ) (vs : List V) (es : List E)
    (e : E) : ℚ := (lpSolve g r c π vs es).2.1.getD (graphID es e) 0

def lpY (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ) (vs : List V) (es : List E)
    (v : V) : ℚ := (lpSolve g r c π vs es).2.2.getD (graphID vs v) 0

theorem lpSolve_spec (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hen : es.Nodup)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    (lpSolve g r c π vs es).1 = true ∧
    Feasible g r (lpX g r c π vs es) (lpY g r c π vs es) ∧
    ∀ x' y', RealFeasible g r x' y' →
      (lp c π (lpY g r c π vs es) (lpX g r c π vs es) : ℝ) ≤ realLP c π y' x' := by
  obtain ⟨x,y,hs,hpnt,hopt⟩ := solveGraphPrimal_spec g r c π
    (graphID vs) (graphID es) vs es (graphID_inj vs hv) (graphID_inj es he)
    hn hen hv he hc hp
  change lpSolve g r c π vs es = _ at hs
  have hx : lpX g r c π vs es = x := by
    funext e
    unfold lpX graphID
    rw [hs]
    have hi := List.idxOf_lt_length_iff.mpr (he e)
    rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getElem_idxOf hi]
  have hy : lpY g r c π vs es = y := by
    funext v
    unfold lpY graphID
    rw [hs]
    have hi := List.idxOf_lt_length_iff.mpr (hv v)
    rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getElem_idxOf hi]
  exact ⟨by rw [hs],by rw [hx,hy]; exact hpnt, by rw [hx,hy]; exact hopt⟩

/-- Complete route from the native LP solver and any concrete certified linear
join implementation. Proof fields never select an LP minimizer or join. -/
def runWithLinear (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hen : es.Nodup)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) (conn : Connected g)
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (linear : (B : Finset (Finset V)) → Finset V → (E → ℚ) → (E → ℚ) →
      Finset (AuxE (E := E) B)) (hlinear : CompactTwins.LinearRule g linear) :
    Output g r c π (fun v => 3 * π v / 8) (lpX g r c π vs es) (lpY g r c π vs es) :=
  runBudgetWithPick g r c π (fun v => 3 * π v / 8)
    (lpX g r c π vs es) (lpY g r c π vs es) linear hlinear vs es hn hv he conn hc hp
    (fun v => div_nonneg (mul_nonneg (by norm_num) (hp v)) (by norm_num))
    (lpSolve_spec g r c π vs es hn hen hv he hc hp).2.1

theorem runWithLinear_spec (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hen : es.Nodup)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) (conn : Connected g)
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (linear : (B : Finset (Finset V)) → Finset V → (E → ℚ) → (E → ℚ) →
      Finset (AuxE (E := E) B)) (hlinear : CompactTwins.LinearRule g linear) :
    let out := runWithLinear g r c π vs es hn hen hv he conn hc hp linear hlinear
    ∀ x' y', RealFeasible g r x' y' →
      (value c π out.assembly.W out.assembly.output : ℝ) ≤ 3/2 * realLP c π y' x' :=
  (runWithLinear g r c π vs es hn hen hv he conn hc hp linear hlinear).optimalComparator
    (lpSolve_spec g r c π vs es hn hen hv he hc hp).2.1 hp
    (lpSolve_spec g r c π vs es hn hen hv he hc hp).2.2

/-- Actual compact join implementation with deterministic live vertex and edge
labels and the certified native rational join machine. -/
def nativeLinear (g : Graph V E) (K : RuntimeJoinInput.KBound) (vs : List V) (es : List E)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) :=
  RuntimeCompactJoin.rawPick g K (fun B => (compactVOrder vs hv B).length)
    (fun B => (compactOrder vs es hv he B).length) (vertexLab vs hv) (edgeLab vs es hv he)

theorem nativeLinear_spec (g : Graph V E) (K : RuntimeJoinInput.KBound) (vs : List V) (es : List E)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) :
    CompactTwins.LinearRule g (nativeLinear g K vs es hv he) :=
  RuntimeCompactJoin.rawPick_spec g K _ _ (vertexLab vs hv) (edgeLab vs es hv he)

/-- Complete deterministic 3/2 approximation. The LP, growth histories,
supplement, parity correction, and Eulerian route are actually computed.
K is a fixed machine-size certificate (not a per-instance solution oracle). -/
def nativeRun (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (K : RuntimeJoinInput.KBound) (vs : List V) (es : List E) (hn : vs.Nodup) (hen : es.Nodup)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) (conn : Connected g)
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    Output g r c π (fun v => 3 * π v / 8) (lpX g r c π vs es) (lpY g r c π vs es) :=
  runWithLinear g r c π vs es hn hen hv he conn hc hp (nativeLinear g K vs es hv he)
    (nativeLinear_spec g K vs es hv he)

theorem nativeRun_spec (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (K : RuntimeJoinInput.KBound) (vs : List V) (es : List E) (hn : vs.Nodup) (hen : es.Nodup)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) (conn : Connected g)
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    let out := nativeRun g r c π K vs es hn hen hv he conn hc hp
    ExecutableEulerV8.Valid g r out.route ∧ ExecutableEulerV8.finish r out.route = r ∧
    ∀ x' y', RealFeasible g r x' y' →
      (value c π (ExecutableEulerV8.visits r out.route) (ExecutableEulerV8.counts out.route) : ℝ)
        ≤ 3/2 * realLP c π y' x' := by
  dsimp only
  let out := nativeRun g r c π K vs es hn hen hv he conn hc hp
  refine ⟨out.route_valid,out.route_closed,?_⟩
  rw [out.route_visits,out.route_counts]
  exact runWithLinear_spec g r c π vs es hn hen hv he conn hc hp
    (nativeLinear g K vs es hv he) (nativeLinear_spec g K vs es hv he)

omit [Fintype V] in
/-- The integral closed-walk comparator gives a feasible real LP vector.
Every positive cut count of a closed walk is even, hence at least two. -/
theorem walk_real_feasible (g : Graph V E) (r : V) (W : Finset V) (n : E → ℕ)
    (h : Walk g r r W n) :
    RealFeasible g r (fun e => (n e : ℝ)) (fun v => if v ∈ W then 1 else 0) := by
  have ht := walk_iff_tour.mp h
  refine ⟨fun _ => Nat.cast_nonneg _,?_,?_,by simp [ht.root],?_⟩
  · intro v
    split <;> norm_num
  · intro v
    split <;> norm_num
  · intro S hr v hv
    by_cases hw : v ∈ W
    · have hp := ht.conn S hr v hv hw
      obtain ⟨k,hk⟩ := ht.even S
      have hh : 2 ≤ ∑ e ∈ g.cut S, n e := by omega
      simp only [hw,ite_true,mul_one,← Nat.cast_sum]
      exact_mod_cast hh
    · simp [hw]
      exact sum_nonneg fun _ _ => Nat.cast_nonneg _

omit [DecidableEq E] in
theorem walk_real_value (c : E → ℚ) (π : V → ℚ) (W : Finset V) (n : E → ℕ) :
    realLP c π (fun v => if v ∈ W then 1 else 0) (fun e => (n e : ℝ)) =
      (value c π W n : ℝ) := by
  unfold realLP value cost counts
  simp only [Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,apply_ite Rat.cast,
    Rat.cast_zero]
  congr 1
  apply sum_congr rfl
  intro v _
  split <;> simp_all

/-- In particular, the executable output is within 3/2 of any integral
feasible rooted closed walk, not merely of a rational relaxation value. -/
theorem nativeRun_walkComparator (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (K : RuntimeJoinInput.KBound) (vs : List V) (es : List E) (hn : vs.Nodup) (hen : es.Nodup)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) (conn : Connected g)
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) (W : Finset V) (n : E → ℕ)
    (h : Walk g r r W n) :
    let out := nativeRun g r c π K vs es hn hen hv he conn hc hp
    value c π (ExecutableEulerV8.visits r out.route) (ExecutableEulerV8.counts out.route)
      ≤ 3/2 * value c π W n := by
  have hb := (nativeRun_spec g r c π K vs es hn hen hv he conn hc hp).2.2 _ _
    (walk_real_feasible g r W n h)
  rw [walk_real_value] at hb
  dsimp only
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using hb

/-- The fixed universal implementation constants are available without any
hypothesis on the current instance. -/
theorem nativeKernelBound_exists : Nonempty RuntimeJoinInput.KBound :=
  WTAP.Frontier.Active.kernelBound_exists

/-- The first route used by the strict two-budget variant, with the same
native LP and native compact join as the 3/2 specialization. -/
def nativeStrictFirst (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (ε : ℚ) (he₀ : 0 ≤ ε) (K : RuntimeJoinInput.KBound)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hen : es.Nodup)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) (conn : Connected g)
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    Output g r c π (TwoBudgets.budget (ε/2) (lpY g r c π vs es) π)
      (lpX g r c π vs es) (lpY g r c π vs es) :=
  runBudgetWithPick g r c π _ (lpX g r c π vs es) (lpY g r c π vs es)
    (nativeLinear g K vs es hv he) (nativeLinear_spec g K vs es hv he)
    vs es hn hv he conn hc hp (TwoBudgets.budget_nonneg (by positivity) _ π hp)
    (lpSolve_spec g r c π vs es hn hen hv he hc hp).2.1

/-- The strict improvement transfer uses the actual first route. Only
ordinary metric TSP rounding remains an external mathematical premise;
this theorem makes no executability claim for that second route. -/
theorem nativeStrict_from_metric (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    {ε : ℚ} (he₀ : 0 < ε) (he₁ : ε ≤ 1/2) (metric : MetricRounding V ε)
    (K : RuntimeJoinInput.KBound) (vs : List V) (es : List E)
    (hn : vs.Nodup) (hen : es.Nodup) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧ ∀ x' y', RealFeasible g r x' y' →
      (value c π W n : ℝ) ≤ (3/2 - (ε : ℝ)^3/16) * realLP c π y' x' := by
  let out := nativeStrictFirst g r c π ε he₀.le K vs es hn hen hv he conn hc hp
  have hpnt := (lpSolve_spec g r c π vs es hn hen hv he hc hp).2.1
  obtain ⟨W,n,hw,hb⟩ := PointwiseV7.strict_from_assembly he₀ he₁ metric conn hc hp hpnt
    out.assembly out.bound
  have hmin := (lpSolve_spec g r c π vs es hn hen hv he hc hp).2.2
  have hε₀ : (0:ℝ) < ε := by exact_mod_cast he₀
  have hε₁ : (ε:ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr he₁
  refine ⟨W,n,hw,fun x' y' p => ?_⟩
  have hb' : (value c π W n : ℝ) ≤
      (3/2 - (ε:ℝ)^3/16) * (lp c π (lpY g r c π vs es) (lpX g r c π vs es) : ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hb
  have hα : (0:ℝ) ≤ 3/2 - (ε:ℝ)^3/16 := by
    have hh : (ε:ℝ)^3 ≤ (1/2:ℝ)^3 := pow_le_pow_left₀ hε₀.le hε₁ _
    linarith
  exact hb'.trans (mul_le_mul_of_nonneg_left (hmin x' y' p) hα)

#print axioms lpSolve_spec
#print axioms nativeLinear_spec
#print axioms nativeRun_spec
#print axioms nativeRun_walkComparator
#print axioms nativeStrict_from_metric

end PCTSP.NativeAssemblyV8
