module

public import Mathlib.Basic.Real.Basic
public import Uniform.Frontier.Projection

@[expose] public section


/-!
The mathematical rescaling algorithm from Time.Rescale and Time.RescaleOuter.
A rational solution of the normal equations defines the specification of
the projection. The executable implementation can use any such solution
by WTAP.Frontier.Projection.eq_of_spec.
-/
noncomputable section
namespace WTAP.Time.Rescale
open Finset
variable {J K : Type} [Fintype J] [Fintype K]

abbrev Matrix (J K : Type) := J → K → ℤ
def val (A : Matrix J K) (v : K → ℝ) (i : J) := ∑ k, (A i k : ℝ) * v k
def strict (A : Matrix J K) := ∃ v, ∀ i, 0 < val A v i
def margin (A : Matrix J K) (B : ℕ) :=
  ∃ v, ∀ i, 1 ≤ val A v i ∧ val A v i ≤ 2^B

variable (A : Matrix J K)

open Matrix in
theorem proj_exists (z : J → ℕ) :
    ∃ y : J → ℚ, (∃ v : K → ℚ, ∀ j, y j = ∑ k, (A j k : ℚ) * v k) ∧
    ∀ k, ∑ j, ((z j : ℚ) - y j) * (A j k : ℚ) = 0 := by
  let M := _root_.Matrix.of fun (i : J) (k : K) => (A i k : ℚ)
  let c (i : J) := (z i : ℚ)
  obtain ⟨v,hv⟩ := WTAP.Frontier.Projection.normal_exists M c
  refine ⟨M *ᵥ v, ⟨v,fun _ => rfl⟩,?_⟩
  have h : Mᵀ *ᵥ (c - M *ᵥ v) = 0 := by
    rw [mulVec_sub,mulVec_mulVec,hv,sub_self]
  rw [mulVec_transpose] at h
  exact fun k => congrFun h k

def proj (z : J → ℕ) := (proj_exists A z).choose

theorem ps (z : J → ℕ) :
    (∃ v : K → ℚ, ∀ j, proj A z j = ∑ k, (A j k : ℚ) * v k) ∧
    ∀ k, ∑ j, ((z j : ℚ) - proj A z j) * (A j k : ℚ) = 0 :=
  (proj_exists A z).choose_spec

variable [LinearOrder J]

def inc (z : J → ℕ) (i j : J) := z j + if j = i then 1 else 0

variable [Nonempty J]

def heaviest (z : J → ℕ) : J :=
  ((univ.filter fun i => z i = univ.sup z).min' (by
    obtain ⟨i,hi,he⟩ := exists_mem_eq_sup univ univ_nonempty z
    exact ⟨i,mem_filter.mpr ⟨hi,he.symm⟩⟩))

def rounds (J : Type) [Fintype J] := 4 * (Fintype.card J)^3

/-- Each increment makes one projection and the last iteration makes
the cut. A return value of none means a strict point was found. -/
def scan : ℕ → (J → ℕ) → Option J × ℕ
  | 0, z => (some (heaviest z),1)
  | r+1, z =>
    let y := proj A z
    let bad := univ.filter (fun j => y j ≤ 0)
    if h : bad.Nonempty then
      let out := scan r (inc z (bad.min' h))
      (out.1,1 + out.2)
    else (none,1)

def outcome (A : Matrix J K) : Option J → Prop
  | none => strict A
  | some i => ∀ v, (∀ j, 0 < val A v j ∧ val A v j ≤ 1) → val A v i ≤ 1/2

def scaled (a : J → ℕ) : Matrix J K := fun i k => 2^(a i) * A i k

def outer : ℕ → (J → ℕ) → Bool × ℕ
  | 0, _ => (false,0)
  | fuel+1, a =>
    let t := scan (scaled A a) (rounds J) (fun _ => 0)
    match t.1 with
    | none => (true,t.2)
    | some i =>
      let r := outer fuel (inc a i)
      (r.1,t.2+r.2)

def run (B : ℕ) := outer A (Fintype.card J*B + 1) (fun _ => 0)

#print axioms ps
end WTAP.Time.Rescale
