module

public import CslibFrontier.Foundations.Data.List.Lookup
public import Uniform.Frontier.RescaleCore
public import Uniform.Frontier.First

@[expose] public section


/-!
The inner rescaling loop uses unary row counters. It discards the projection
after each step. The empty list marks early success and remains fixed under
all subsequent steps. The final search returns the row count in this case.
-/
namespace WTAP.Frontier.Inner
open Cslib.LinearAlgebra Turing.MultiTapeTM WTAP.Time

def bump (z : List ℕ) (j : ℕ) := z.set j (z.getD j 0 + 1)

theorem bump_nil (j : ℕ) : bump [] j = [] := by simp [bump]

theorem bump_spec {n : ℕ} (a : Fin n → ℕ) (j : Fin n) :
    bump (List.ofFn a) j.val = List.ofFn (Rescale.inc a j) := by
  rw [bump,Raw.tab_get,List.set_ofFn]
  apply congrArg List.ofFn
  funext k
  by_cases hk : k = j <;> simp [Rescale.inc,hk]

/-- An in-range increment adds exactly two bits to the list encoding.
An out-of-range update leaves the list unchanged. -/
theorem bump_growth (z : List ℕ) (j : ℕ) :
    (encList encUnary (bump z j)).length ≤ (encList encUnary z).length + 2 := by
  unfold bump
  by_cases hj : j < z.length
  · rw [List.getD_eq_getElem _ _ hj]
    have h := length_encList_set_eq encUnary z j z[j] (z[j] + 1) (List.getElem?_eq_getElem hj)
    simp only [encUnary_apply,List.length_replicate] at h
    omega
  · rw [List.set_eq_of_length_le (Nat.le_of_not_gt hj)]
    exact Nat.le_add_right _ _

def bad (n : ℕ) (y : List ℚ) :=
  Selection.first n (fun j => decide (y.getD j 0 ≤ 0)) n

def step (A : RatTable) (z : List ℕ) :=
  let y := Projection.project A (z.map fun v : ℕ => (v : ℚ))
  let j := bad z.length y
  if j < z.length then bump z j else []

theorem step_nil (A : RatTable) : step A [] = [] := by simp [step]

theorem step_growth (A : RatTable) (z : List ℕ) :
    (encList encUnary (step A z)).length ≤ (encList encUnary z).length + 2 := by
  unfold step
  dsimp only
  split
  · exact bump_growth _ _
  · simp [length_encList]

def pick (d : ℕ) (z : List ℕ) :=
  Selection.first z.length (fun j => decide (z.getD j 0 = z.foldl max 0)) d

def scan (A : RatTable) :=
  pick A.numRows ((step A)^[4 * A.numRows ^ 3] (List.replicate A.numRows 0))

#print axioms bump_spec
#print axioms step_growth
end WTAP.Frontier.Inner
