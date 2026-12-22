module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
public import Uniform.Frontier.Inner
public import Uniform.Frontier.ProjectionTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

@[expose] public section


/-!
Cost of the projected row scan. Each round solves a fresh rational
system. Only the unary counters survive to the next round, so two
additional bits per iteration suffice for the state growth bound.
-/
namespace WTAP.Frontier.Inner
open Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable

abbrev countsEnc := encList encUnary

theorem bump_time : ComputableInPolyTime (fun z : List ℕ × ℕ => bump z.1 z.2)
    (encProd countsEnc encUnary) countsEnc := by
  have x := fst countsEnc encUnary
  have i := snd countsEnc encUnary
  exact listSetWithInput encUnary x i (unary_succ.comp (listGetDWithInput x i 0))

theorem bad_time : ComputableInPolyTime (fun z : ℕ × List ℚ => bad z.1 z.2)
    (encProd encUnary Projection.vectorEnc) encUnary := by
  have n := fst encUnary Projection.vectorEnc
  have x := fst (encProd encUnary Projection.vectorEnc) encUnary
  have q := listGetDWithInput x.snd' (snd _ _) 0
  exact Selection.first_time (f := fun z j => decide (z.2.getD j 0 ≤ 0)) n n
    (rat_le' q (const 0))

theorem step_time : ComputableInPolyTime (fun z : RatTable × List ℕ => step z.1 z.2)
    (encProd RatTable.enc countsEnc) countsEnc := by
  have table := fst RatTable.enc countsEnc
  have counts := snd RatTable.enc countsEnc
  have n := (length_list encUnary).comp counts
  have cast := mapWithInput (f := fun _ (v : ℕ) => (v : ℚ)) counts
    (rat_natCast.comp (unary_to_binary.comp (snd _ _)))
  have y := Projection.project_time.comp (table.prod cast)
  have i := bad_time.comp (n.prod y)
  simpa only [step,Function.comp_apply,decide_eq_true_eq] using
    (unary_lt.comp (i.prod n)).ite (bump_time.comp (counts.prod i)) (const [])

theorem pick_time : ComputableInPolyTime (fun z : ℕ × List ℕ => pick z.1 z.2)
    (encProd encUnary countsEnc) encUnary := by
  have n := (length_list encUnary).comp (snd encUnary countsEnc)
  have x := fst (encProd encUnary countsEnc) encUnary
  have k := listGetDWithInput x.snd' (snd _ _) 0
  exact Selection.first_time (f := fun z j => decide (z.2.getD j 0 = z.2.foldl max 0))
    n (fst _ _) (k.decide_eq' ((unary_foldl_max 0).comp x.snd'))

theorem scan_time : ComputableInPolyTime scan RatTable.enc encUnary := by
  have n : ComputableInPolyTime (fun A : RatTable => A.numRows) RatTable.enc encUnary := by
    polytime
  have r := unary_mul' (const 4) ((unary_pow 3).comp n)
  have init : ComputableInPolyTime (fun A : RatTable => List.replicate A.numRows 0)
      RatTable.enc countsEnc := replicate n (const 0)
  have loop := iterateWith_of_bounded_growth (step := step) id' r init step_time
    (.const 2) step_growth
  exact pick_time.comp (n.prod loop)

#print axioms scan_time
end WTAP.Frontier.Inner
