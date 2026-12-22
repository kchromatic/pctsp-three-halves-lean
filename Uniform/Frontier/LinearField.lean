module

public import Uniform.Frontier.FeasibleSpec
public import Uniform.Frontier.ProjectionTime

@[expose] public section


/-!
CSLib's exact elimination detects consistency over the rationals. A real
solution of the same rational equations suffices. Apply a rational-linear
retraction to each coordinate to prove consistency. Only the executable
elimination is used to compute the returned coordinates.
-/
namespace WTAP.Frontier.Linear
open Cslib.LinearAlgebra Matrix

/-- Rational equations with a real solution have a rational solution. -/
theorem descend {I J : Type} [Fintype I] (A : Matrix J I ℚ) (b : J → ℚ)
    (x : I → ℝ) (hx : ∀ j, ∑ i, (A j i : ℝ) * x i = b j) :
    ∃ q, A *ᵥ q = b := by
  obtain ⟨p,hp⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Rat.cast_injective)
  have fixed (v : ℚ) : p (v : ℝ) = v := LinearMap.congr_fun hp v
  have mul (v : ℚ) (w : ℝ) : p ((v : ℝ) * w) = v * p w := by
    rw [← Rat.smul_def, p.map_smul, smul_eq_mul]
  refine ⟨fun i => p (x i), ?_⟩
  funext j
  change ∑ i, A j i * p (x i) = b j
  simpa only [map_sum,mul,fixed] using congrArg p (hx j)

def output (z : LinearSystemInput) := (ratSolve z).solution.getD []

theorem output_spec (z : LinearSystemInput) (x : Fin z.matrix.numCols → ℝ)
    (hx : ∀ j : Fin z.matrix.numRows,
      ∑ i, (z.matrix.toMatrix j i : ℝ) * x i = (z.rhs.getD j.val 0 : ℝ)) :
    (output z).length = z.matrix.numCols ∧
    ∀ j : Fin z.matrix.numRows, ∑ i, (z.matrix.toMatrix j i : ℝ) *
      ((output z).getD i.val 0 : ℝ) = (z.rhs.getD j.val 0 : ℝ) := by
  have sol := ratSolve_spec z
  have ex := descend z.matrix.toMatrix (fun j => z.rhs.getD j.val 0) x hx
  unfold output
  cases h : (ratSolve z).solution with
  | none => exact (sol.2.mp h ex).elim
  | some v =>
    obtain ⟨hlen,hv⟩ := sol.1 v h
    refine ⟨hlen, fun j => ?_⟩
    have eq : ∑ i, z.matrix.toMatrix j i * v.getD i.val 0 = z.rhs.getD j.val 0 := congrFun hv j
    simpa only [Rat.cast_sum,Rat.cast_mul,Option.getD_some] using congrArg (fun q : ℚ => (q : ℝ)) eq

#print axioms output_spec
end WTAP.Frontier.Linear
