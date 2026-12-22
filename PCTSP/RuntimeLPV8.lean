module

public import PCTSP.CompactLPRootV8
public import Uniform.Frontier.HomSolve
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

@[expose] public section

/-!
Native 4.37 exact rooted LP backend. The two abstract interfaces in
CompactLPNormalV8 are instantiated by the actual WTAP and CSLib Frontier
theorems. Runtime is certified for the serialized normalized matrix and
rational decoding. Graph-to-matrix tape compilation and its runtime are
proved separately in RuntimeLPCompileV8 and RuntimeLPGraphV8.
-/
namespace PCTSP.CompactLPSolverV8
open Finset Matrix
open Turing.MultiTapeTM ComputableInPolyTime

private theorem normal_cast {X Y : Type} [Fintype X] (M : X → Y → ℤ)
    (q : X → ℚ) : Normal M q ↔ WTAP.Frontier.Hom.Normal M (fun j => (q j : ℝ)) := by
  unfold Normal WTAP.Frontier.Hom.Normal
  constructor
  · rintro ⟨hn,hs,he⟩
    refine ⟨?_,?_,?_⟩
    · intro j
      change 0 ≤ (q j : ℝ)
      exact_mod_cast hn j
    · change ∑ j, (q j : ℝ) = 1
      exact_mod_cast hs
    · intro i
      change ∑ j, (M j i : ℝ) * (q j : ℝ) = 0
      exact_mod_cast he i
  · rintro ⟨hn,hs,he⟩
    simp only at hn hs he
    exact ⟨fun j => by exact_mod_cast hn j, by exact_mod_cast hs,
      fun i => by exact_mod_cast he i⟩

/-- Rational version of the actual WTAP homogeneous backend, not an
extra promise about a new oracle. -/
theorem native_hom_solves : HomSolves WTAP.Frontier.Hom.answer := by
  intro X Y _ _ _ cols rows M hn hc hr hd
  rcases WTAP.Frontier.Hom.answer_spec cols rows M hn hc hr hd with ⟨q,hq,hv⟩ | ⟨hq,hno⟩
  · exact Or.inl ⟨q,hq,(normal_cast M q).2 hv⟩
  · exact Or.inr ⟨hq, fun ⟨q,hv⟩ => hno ⟨_,(normal_cast M q).1 hv⟩⟩

/-- Small rational solution of an integer affine system from the
actual Frontier theorem. The latter is stronger, bounding both its
common denominator and all numerators. -/
theorem native_small_basic {K L : Type} [Fintype K] [Fintype L]
    (A : K → L → ℤ) (b : K → ℤ) (B : ℕ) : SmallBasic A b B := by
  intro hA hb ⟨z,hz⟩
  let M : Matrix K L ℤ := A
  have ha (i : K) (j : L) : |M i j| ≤ (B:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hA i j
  have hbb (i : K) : |b i| ≤ (B:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hb i
  have hAx : M.map (Int.cast : ℤ → ℚ) *ᵥ z = fun i => (b i : ℚ) := by
    funext i
    change (∑ j, (M i j : ℚ) * z j) = (b i : ℚ)
    exact hz.2 i
  obtain ⟨d,p,hd,hp,hAp,_,hsize⟩ :=
    Matrix.exists_int_nonneg_mulVec_eq ha hbb (fun j => hz.1 j) hAx
  refine ⟨d,p,hd,fun j => hp j,fun i => ?_,hsize⟩
  simpa [Matrix.mulVec,dotProduct,M,Pi.smul_apply,smul_eq_mul] using congrFun hAp i

open Model CompactRootFlowV7

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- A single actual WTAP answer call yields an exact rooted LP optimizer
against all arbitrary real feasible points. Both previous backend premises
are discharged constructively by verified source theorems. -/
theorem native_root_lp (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (k : ℕ) (hk : 1 ≤ k) (hc : ∀ e, RatBits k (c e)) (hp : ∀ v, RatBits k (π v))
    (hcn : ∀ e, 0 ≤ c e) (hpn : ∀ v, 0 ≤ π v)
    (cols : List (Option (Option (RootVar V E)))) (rows : List (Option (RootRow V E)))
    (hn : cols.Nodup) (hcol : ∀ j, j ∈ cols) (hr : rows.Nodup) (hrow : ∀ i, i ∈ rows) :
    ∃ q, WTAP.Frontier.Hom.answer (rootData g r c π k cols rows) = (true,cols.map q) ∧
      let p : Var V E → ℚ := fun j => decode q (.inl j)
      0 < q none ∧ Model.Feasible g r (xcoord p) (ycoord p) ∧
        ∀ x' y', Model.RealFeasible g r x' y' →
          (Model.lp c π (ycoord p) (xcoord p) : ℝ) ≤ realLP c π y' x' :=
  solve_root g r c π k hk hc hp hcn hpn _ native_hom_solves
    (native_small_basic _ _ _) cols rows hn hcol hr hrow

/-- Exact polynomial multitape computation on the matrix wire format.
The graph-to-matrix encoding is not timed by this theorem. -/
theorem native_hom_time :
    ComputableInPolyTime WTAP.Frontier.Hom.answer WTAP.Frontier.Hom.dataEnc
      (encProd encBool (encList encRat)) :=
  WTAP.Frontier.Hom.answer_time

/-- Canonical chart ordering: homogenizer, cap slack, then affine variables. -/
def columns {A : Type} (xs : List A) : List (Option (Option A)) :=
  none :: some none :: xs.map (fun j => some (some j))

def equations {A : Type} (rs : List A) : List (Option A) :=
  none :: rs.map some

private theorem cols_complete {A : Type} (xs : List A) (hn : xs.Nodup)
    (he : ∀ a, a ∈ xs) :
    (columns xs).Nodup ∧ ∀ j, j ∈ columns xs := by
  refine ⟨?_,?_⟩
  · simp [columns]
    exact hn.map (fun _ _ h => by simpa using h)
  · rintro (_|(_|j)) <;> simp [columns,he]

private theorem eqns_complete {A : Type} (rs : List A) (hn : rs.Nodup)
    (he : ∀ a, a ∈ rs) :
    (equations rs).Nodup ∧ ∀ i, i ∈ equations rs := by
  refine ⟨?_,?_⟩
  · simp [equations]
    exact hn.map (fun _ _ h => by simpa using h)
  · rintro (_|i) <;> simp [equations,he]

/-- On success, decode all affine coordinates by dividing them by the
positive homogenizer. Total on malformed input and solver failure. -/
def readout (q : List ℚ) : List ℚ :=
  q.tail.tail.map fun v => v * (q.headD 0)⁻¹

def solveRaw (data : WTAP.Frontier.Hom.Data) : Bool × List ℚ :=
  let a := WTAP.Frontier.Hom.answer data
  (a.1, readout a.2)

theorem readout_time : ComputableInPolyTime readout (encList encRat) (encList encRat) := by
  unfold readout
  refine mapWithInput ((listTail _).comp (listTail _)) ?_
  exact rat_mul' (snd _ _) (rat_inv' (listHeadDWithInput (fst _ _) (const 0)))

/-- This actual machine solves and decodes the serialized matrix in
polynomial time, without either a flow or LP primitive left as an axiom. -/
theorem solveRaw_time :
    ComputableInPolyTime solveRaw WTAP.Frontier.Hom.dataEnc (encProd encBool (encList encRat)) := by
  have h := native_hom_time
  exact h.fst'.prod (readout_time.comp h.snd')

/-- Raw solver output is the ordered list of affine coordinates, of which
the distinguished primal coordinates give the globally optimal x and y. -/
theorem solveRaw_spec (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (k : ℕ) (hk : 1 ≤ k) (hc : ∀ e, RatBits k (c e)) (hp : ∀ v, RatBits k (π v))
    (hcn : ∀ e, 0 ≤ c e) (hpn : ∀ v, 0 ≤ π v)
    (xs : List (RootVar V E)) (rs : List (RootRow V E))
    (hn : xs.Nodup) (hcol : ∀ j, j ∈ xs) (hr : rs.Nodup) (hrow : ∀ i, i ∈ rs) :
    ∃ z, solveRaw (rootData g r c π k (columns xs) (equations rs)) = (true,xs.map z) ∧
      let p : Var V E → ℚ := fun j => z (.inl j)
      Model.Feasible g r (xcoord p) (ycoord p) ∧
        ∀ x' y', Model.RealFeasible g r x' y' →
          (Model.lp c π (ycoord p) (xcoord p) : ℝ) ≤ realLP c π y' x' := by
  have ⟨hn',hc'⟩ := cols_complete xs hn hcol
  have ⟨hr',hd'⟩ := eqns_complete rs hr hrow
  obtain ⟨q,hq,hp',hopt⟩ := native_root_lp g r c π k hk hc hp hcn hpn
    (columns xs) (equations rs) hn' hc' hr' hd'
  refine ⟨decode q, ?_, hopt⟩
  unfold solveRaw
  rw [hq]
  simp [readout,columns,decode,div_eq_mul_inv,List.map_map,Function.comp_def]

end PCTSP.CompactLPSolverV8
