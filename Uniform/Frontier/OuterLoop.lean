module

public import Uniform.Frontier.OuterScale
public import Uniform.Frontier.Inner

@[expose] public section


/-!
The persistent state of the outer loop is a list of row exponents.
A successful scan clears this list. Further iterations keep it empty.
On a nonempty matrix the initial list is nonempty, and every failed
scan increments exactly one exponent, preserving the length.
-/
namespace WTAP.Frontier.Outer
open WTAP.Time Cslib.LinearAlgebra Turing.MultiTapeTM

variable (scan : RatTable → ℕ)

def step (A : RatTable) (a : List ℕ) :=
  let j := scan (scale A a)
  if j < a.length then Inner.bump a j else []

theorem step_growth (A : RatTable) (a : List ℕ) :
    (encList encUnary (step scan A a)).length ≤ (encList encUnary a).length + 2 := by
  unfold step
  dsimp only
  split
  · exact Inner.bump_growth _ _
  · simp [length_encList]

theorem iter_nil (A : RatTable) (fuel : ℕ) : (step scan A)^[fuel] [] = [] := by
  exact Function.iterate_fixed (show step scan A [] = [] by simp [step]) fuel

def runWith (A : RatTable) (B : ℕ) : Bool :=
  let a := (step scan A)^[A.numRows * B + 1] (List.replicate A.numRows 0)
  decide (a.length = 0)

variable (hscan : ∀ (A : RatTable) (M : Rescale.Matrix (Fin A.numRows) (Fin A.numCols))
    [NeZero A.numRows], (∀ i j, A.toMatrix i j = (M i j : ℚ)) →
    scan A = ((Rescale.scan M (Rescale.rounds (Fin A.numRows)) (fun _ => 0)).1.map
      Fin.val).getD A.numRows)
variable (A : RatTable) (M : Rescale.Matrix (Fin A.numRows) (Fin A.numCols))
    [NeZero A.numRows] (h : ∀ i j, A.toMatrix i j = (M i j : ℚ))

include hscan h
theorem iter_spec (fuel : ℕ) (a : Fin A.numRows → ℕ) :
    decide (((step scan A)^[fuel] (List.ofFn a)).length = 0) = (Rescale.outer M fuel a).1 := by
  induction fuel generalizing a with
  | zero => simp [Rescale.outer,NeZero.ne A.numRows]
  | succ fuel ih =>
    have hs : scan (scale A (List.ofFn a)) =
        ((Rescale.scan (Rescale.scaled M a) (Rescale.rounds (Fin A.numRows))
          (fun _ => 0)).1.map Fin.val).getD A.numRows :=
      @hscan (scale A (List.ofFn a)) (Rescale.scaled M a)
        (inferInstanceAs (NeZero A.numRows)) (scale_spec A M h a)
    rw [Function.iterate_succ_apply,Rescale.outer]
    rw [step]
    simp only [hs,List.length_ofFn]
    cases (Rescale.scan (Rescale.scaled M a) (Rescale.rounds (Fin A.numRows))
        (fun _ => 0)).1 with
    | none => simp [iter_nil]
    | some i => simp only [Option.map_some,Option.getD_some,ite_eq_left i.isLt,Inner.bump_spec,ih]

theorem runWith_spec (B : ℕ) : runWith scan A B = (Rescale.run M B).1 := by
  simpa only [runWith,Rescale.run,Fintype.card_fin,List.ofFn_const] using
    iter_spec scan hscan A M h (A.numRows * B + 1) (fun _ => 0)

#print axioms runWith_spec
end WTAP.Frontier.Outer
