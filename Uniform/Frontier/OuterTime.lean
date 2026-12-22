module

public import Uniform.Frontier.OuterLoop
public import Uniform.Frontier.InnerTime

@[expose] public section


/-!
Cost of bounded outer iteration. The number of calls to the scan is
polynomial in the row count and unary budget. Each iteration starts
from the original table and the current unary exponents.
-/
namespace WTAP.Frontier.Outer
open Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable

variable (scan : RatTable → ℕ) (hscan : ComputableInPolyTime scan RatTable.enc encUnary)

include hscan in
theorem step_time : ComputableInPolyTime (fun z : RatTable × List ℕ => step scan z.1 z.2)
    (encProd RatTable.enc Inner.countsEnc) Inner.countsEnc := by
  have a := snd RatTable.enc Inner.countsEnc
  have n := (length_list encUnary).comp a
  have j := hscan.comp scale_time
  simpa only [step,Function.comp_apply,decide_eq_true_eq] using
    (unary_lt.comp (j.prod n)).ite (Inner.bump_time.comp (a.prod j)) (const [])

include hscan in
theorem runWith_time :
    ComputableInPolyTime (fun z : RatTable × ℕ => runWith scan z.1 z.2)
      (encProd RatTable.enc encUnary) encBool := by
  have A := fst RatTable.enc encUnary
  have n : ComputableInPolyTime (fun z : RatTable × ℕ => z.1.numRows)
      (encProd RatTable.enc encUnary) encUnary := by polytime
  have fuel := unary_succ.comp (unary_mul' n (snd _ _))
  have init : ComputableInPolyTime (fun z : RatTable × ℕ => List.replicate z.1.numRows 0)
      (encProd RatTable.enc encUnary) Inner.countsEnc := replicate n (const 0)
  have loop := iterateWith_of_bounded_growth (step := step scan) A fuel init
    (step_time scan hscan) (.const 2) (fun z => step_growth scan z.1)
  exact ((length_list encUnary).comp loop).decide_eq' (const 0)

def run (A : RatTable) (B : ℕ) := runWith Inner.scan A B

theorem run_time : ComputableInPolyTime (fun z : RatTable × ℕ => run z.1 z.2)
    (encProd RatTable.enc encUnary) encBool :=
  runWith_time Inner.scan Inner.scan_time

#print axioms run_time
end WTAP.Frontier.Outer
