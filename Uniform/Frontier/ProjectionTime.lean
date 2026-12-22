module

public import Uniform.Frontier.Projection

@[expose] public section


/-!
Cost of forming and solving the normal equations, then multiplying
the original matrix by the selected rational coefficient vector.
-/
namespace WTAP.Frontier.Projection
open Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable Cslib.LinearAlgebra.LinearSystemInput Cslib.LinearAlgebra.LinearSolveResult

abbrev vectorEnc := encList encRat
abbrev inputEnc := encProd RatTable.enc vectorEnc

theorem normal_time : ComputableInPolyTime (fun z : RatTable × List ℚ => normal z.1 z.2)
    inputEnc LinearSystemInput.enc := by
  unfold inputEnc vectorEnc
  polytime [normal,gram,sum,get]

theorem coeff_time : ComputableInPolyTime (fun z : RatTable × List ℚ => coeff z.1 z.2)
    inputEnc vectorEnc := by
  have h := ratSolve_computableInPolyTime.comp normal_time
  unfold coeff
  polytime

theorem project_time : ComputableInPolyTime (fun z : RatTable × List ℚ => project z.1 z.2)
    inputEnc vectorEnc := by
  have h := coeff_time
  unfold inputEnc vectorEnc at h ⊢
  polytime [project,sum,get]

#print axioms project_time
end WTAP.Frontier.Projection
