module

public import Uniform.Frontier.RescaleCore

@[expose] public section


/-!
Keep exponents in unary and form the scaled table afresh for each scan.
The rational powers are computed from the corresponding unary counter,
so producing a row with large entries still costs polynomial time.
-/
namespace WTAP.Frontier.Outer
open WTAP.Time Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable

def scale (A : RatTable) (a : List ℕ) : RatTable :=
  ⟨A.numRows,A.numCols,(List.range A.numRows).map fun i =>
    (List.range A.numCols).map fun j => (2 : ℚ) ^ a.getD i 0 * A.entry i j⟩

theorem scale_time : ComputableInPolyTime (fun z : RatTable × List ℕ => scale z.1 z.2)
    (encProd RatTable.enc (encList encUnary)) RatTable.enc := by
  polytime [scale]

theorem scale_spec (A : RatTable) (M : Rescale.Matrix (Fin A.numRows) (Fin A.numCols))
    (h : ∀ i j, A.toMatrix i j = (M i j : ℚ)) (a : Fin A.numRows → ℕ)
    (i : Fin A.numRows) (j : Fin A.numCols) :
    (scale A (List.ofFn a)).toMatrix i j = (Rescale.scaled M a i j : ℚ) := by
  have ha : (List.ofFn a).getD i.val 0 = a i := by
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  simp only [scale,Cslib.RowTable.toMatrix,Cslib.RowTable.entry,Projection.read_map]
  change (2 : ℚ) ^ (List.ofFn a).getD i.val 0 * A.toMatrix i j = _
  rw [ha,h]
  simp [Rescale.scaled]

#print axioms scale_time
#print axioms scale_spec
end WTAP.Frontier.Outer
