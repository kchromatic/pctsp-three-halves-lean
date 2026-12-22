module

public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-
The definitions of unary, signed and rational encodings and polynomial
time adapt material from CslibFrontier at f18cfe4f675c142f9502e3cc33191ad2d4212ee0,
Computability/Machines/Turing/MultiTape/{Encodings/{Unary,IntBinary,Rat},PolyTime}.
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Upstream authors include Christian Reitwiessner, Samuel Schlesinger and Karn Seth.
Released under the Apache 2.0 license in LICENSE.
The definitions here use only Cslib and Mathlib imports.
-/

@[expose] public section

/-!
# Prize-collecting traveling salesman at and below three halves

The first guarantee is unconditional. The two strict improvements assume
a polynomial-time algorithm for rounding an optimal metric TSP subtour
solution. The hypothesis and conclusion use the same machine model.
-/

namespace PCTSP.Challenge

open Cslib.Encoding

/-! ## Machines and binary data

Instances have explicit lists of edges, lengths and penalties. Labels,
sizes and output multiplicities use unary codes. The numerator magnitude
and positive denominator of each reduced rational use binary codes.
The signed and rational encodings follow CslibFrontier's MultiTape
encodings (Apache 2.0). Products and lists use Cslib's delimiters.
-/

def unary : ℕ ↪ List Bool :=
  ⟨fun n => List.replicate n true, fun _ _ h => by simpa using congrArg List.length h⟩

def signed : ℤ ↪ List Bool :=
  ⟨fun z => decide (z < 0) :: encNat z.natAbs, fun z w h => by
    have hs : z < 0 ↔ w < 0 := decide_eq_decide.mp (List.cons.inj h).1
    have he := encNat.injective (List.cons.inj h).2
    cases z <;> cases w
    · exact congrArg Int.ofNat he
    · exact False.elim ((not_lt_of_ge (Int.natCast_nonneg _)) (hs.mpr (Int.negSucc_lt_zero _)))
    · exact False.elim ((not_lt_of_ge (Int.natCast_nonneg _)) (hs.mp (Int.negSucc_lt_zero _)))
    · exact congrArg Int.negSucc (Nat.succ.inj he)⟩

def rational : ℚ ↪ List Bool :=
  ⟨fun q => encProd signed encNat (q.num, q.den), fun x y h => by
    have he := (encProd signed encNat).injective h
    exact Rat.ext (congrArg Prod.fst he) (congrArg Prod.snd he)⟩

abbrev graphEnc := encProd (encProd unary (encList (encProd unary unary)))
  (encProd unary (encProd (encList rational) (encList rational)))
abbrev walkEnc := encProd encBool (encProd (encList encBool)
  (encProd (encList unary) (encList (encProd unary unary))))
abbrev rounderEnc := encProd (encList (encList rational)) (encList rational)
abbrev citiesEnc := encList unary

/-- A deterministic multitape Turing machine computes the specified
function in time and space polynomial in the encoded input length. -/
def PolyTime {A B : Type} (f : A → B) (i : A ↪ List Bool) (o : B ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, Cslib.PolynomiallyBounded t ∧ Cslib.PolynomiallyBounded s ∧
    Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength f i o t s

/-! ## The rooted degree-free cut relaxation

The input gives the number of vertices, a list of undirected edges (parallel
edges have distinct indices), the depot, edge lengths and vertex penalties.
The output records success, the visited vertices, the multiplicities and
the walk itself. Each step names the edge and its arrival vertex.
-/

abbrev Instance := (ℕ × List (ℕ × ℕ)) × ℕ × List ℚ × List ℚ
abbrev Output := Bool × List Bool × List ℕ × List (ℕ × ℕ)
abbrev Route (n m : ℕ) := List (Fin m × Fin n)

section Graph
variable {n m : ℕ} (a b : Fin m → Fin n)

/-- An undirected edge contributes once to a cut whose shores separate its ends. -/
def cut (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun e => (a e ∈ S ∧ b e ∉ S) ∨ (b e ∈ S ∧ a e ∉ S)

def connected : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → (cut a b S).Nonempty

def follows : Fin n → Route n m → Prop
  | _, [] => True
  | v, (e,w)::p =>
    ((a e = v ∧ b e = w) ∨ (a e = w ∧ b e = v)) ∧ follows w p

def endpoint : Fin n → Route n m → Fin n
  | v, [] => v
  | _, (_,w)::p => endpoint w p

def visited : Fin n → Route n m → Finset (Fin n)
  | v, [] => {v}
  | v, (_,w)::p => insert v (visited w p)

def used : Route n m → Fin m → ℕ
  | [] => 0
  | (e,_)::p => (fun i => if i = e then 1 else 0) + used p

def closed (r : Fin n) (p : Route n m) := follows a b r p ∧ endpoint r p = r

def output (r : Fin n) (p : Route n m) : Output :=
  (true, List.ofFn (fun v => decide (v ∈ visited r p)), List.ofFn (used p),
    p.map fun u => (u.1.val, u.2.val))

variable (r : Fin n) (c : Fin m → ℚ) (π : Fin n → ℚ)

def price (p : Route n m) : ℚ :=
  (∑ e, c e * (used p e : ℚ)) + ∑ v, if v ∈ visited r p then 0 else π v

def feasible (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ v, 0 ≤ y v) ∧ (∀ v, y v ≤ 1) ∧ y r = 1 ∧
  ∀ S : Finset (Fin n), r ∉ S → ∀ v ∈ S, 2 * y v ≤ ∑ e ∈ cut a b S, x e

/-- The order of quantifiers is essential. The algorithm returns one
walk which competes with every feasible real LP point simultaneously. -/
def guarantee (ρ : ℚ) (o : Output) : Prop :=
  ∃ p : Route n m, o = output r p ∧ closed a b r p ∧
    (∀ x y, feasible a b r x y →
      (price r c π p : ℝ) ≤ (ρ : ℝ) *
        ((∑ e, (c e : ℝ) * x e) + ∑ v, (1 - y v) * (π v : ℝ))) ∧
    ∀ q : Route n m, closed a b r q → price r c π p ≤ ρ * price r c π q
end Graph

/-- The machine is timed on all encoded inputs. Correctness is required
on connected instances with well-formed labels and nonnegative weights. -/
def Vertex (ρ : ℚ) : Prop :=
  ∃ A : Instance → Output, PolyTime A graphEnc walkEnc ∧
    ∀ z : Instance, ∀ (hr : z.2.1 < z.1.1)
      (he : ∀ i ∈ z.1.2, i.1 < z.1.1 ∧ i.2 < z.1.1),
      z.2.2.1.length = z.1.2.length → z.2.2.2.length = z.1.1 →
      (∀ w ∈ z.2.2.1, 0 ≤ w) → (∀ w ∈ z.2.2.2, 0 ≤ w) →
      let a := fun e : Fin z.1.2.length =>
        (⟨(z.1.2.get e).1, (he _ (List.get_mem ..)).1⟩ : Fin z.1.1)
      let b := fun e : Fin z.1.2.length =>
        (⟨(z.1.2.get e).2, (he _ (List.get_mem ..)).2⟩ : Fin z.1.1)
      connected a b → guarantee a b ⟨z.2.1,hr⟩
        (fun e => z.2.2.1.getD e.val 0) (fun v => z.2.2.2.getD v.val 0) ρ (A z)

/-! ## The single external metric-TSP premise

The rounder receives a rational distance matrix and an optimal rational
subtour vector listed in row-major order. Opposite orientations label two
copies of the same undirected edge. A tour starts at vertex zero, visits
all cities and returns to zero. Repetitions are permitted.
-/

abbrev Rounder := (List (List ℚ) × List ℚ) → List ℕ

section Metric
variable {n : ℕ}

def metric (d : Fin n → Fin n → ℚ) : Prop :=
  (∀ i j, 0 ≤ d i j) ∧ (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧
  (∀ i j k, d i k ≤ d i j + d j k) ∧ (∀ i j, i ≠ j → 0 < d i j)

def capacity (q : Fin n × Fin n → ℚ) (S : Finset (Fin n)) : ℚ :=
  ∑ e, q e * (if e.1 ∈ S then if e.2 ∈ S then 0 else 1 else if e.2 ∈ S then 1 else 0)

def subtour (q : Fin n × Fin n → ℚ) : Prop :=
  (∀ e, 0 ≤ q e) ∧ (∀ i j, 0 < q (i,j) → i ≠ j) ∧
  (∀ i, capacity q {i} = 2) ∧
  ∀ S : Finset (Fin n), (∃ i, i ∈ S) → (∃ j, j ∉ S) → 2 ≤ capacity q S

def lengthLP (d : Fin n → Fin n → ℚ) (q : Fin n × Fin n → ℚ) :=
  ∑ e, q e * d e.1 e.2

def lastCity : Fin n → List (Fin n) → Fin n
  | i, [] => i
  | _, j::js => lastCity j js

def travel (d : Fin n → Fin n → ℚ) : Fin n → List (Fin n) → ℚ
  | _, [] => 0
  | i, j::js => d i j + travel d j js

def pack (d : Fin n → Fin n → ℚ) (q : Fin n × Fin n → ℚ) :=
  let vs := List.finRange n
  (vs.map fun i => vs.map (d i), (vs.flatMap fun i => vs.map (Prod.mk i)).map q)

def TSP (ε : ℚ) : Prop :=
  ∃ f : Rounder, PolyTime f rounderEnc citiesEnc ∧
    ∀ (N : ℕ) (d : Fin N → Fin N → ℚ) (r : Fin N) (q : Fin N × Fin N → ℚ),
      r.val = 0 → 2 < N → metric d → subtour q →
      (∀ z, subtour z → lengthLP d q ≤ lengthLP d z) →
      ∃ js : List (Fin N), f (pack d q) = js.map Fin.val ∧ lastCity r js = r ∧
        (∀ i, i ∈ r::js) ∧ travel d r js ≤ (3/2-ε) * lengthLP d q
end Metric

/-- The degree-free cut-LP guarantee, with polynomial bit time. -/
theorem three_halves : Vertex (3/2) := by
  sorry

/-- Transfer a strict LP-relative metric-TSP saving to vertex PCTSP. -/
theorem transfer {ε : ℚ} (hε : 0 < ε) (hu : ε ≤ 1/2) (h : TSP ε) :
    Vertex (3/2-ε^3/16) := by
  sorry

/-- The KKO specialization is conditional on the timed rounder. -/
theorem at_kko (h : TSP (1/10^36)) : Vertex (3/2-(1/10^108)/16) := by
  sorry

end PCTSP.Challenge
