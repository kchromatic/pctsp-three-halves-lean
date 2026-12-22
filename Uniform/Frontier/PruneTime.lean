module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
public import Uniform.Frontier.Prune

@[expose] public section


/-!
Cost of deletion with a polynomial-time decision procedure. The only
state kept between queries is a unary cursor and a bit mask. On every
input the mask keeps its length and the cursor grows by one.
-/
namespace WTAP.Frontier.Prune
open WTAP.Time Decision Compress Turing.MultiTapeTM ComputableInPolyTime

abbrev stateEnc := encProd encUnary keyEnc

theorem diagonal_time :
    ComputableInPolyTime (fun z : ℕ × Tape => diagonal z.1 z.2) stateEnc keysEnc := by
  have n := fst encUnary keyEnc
  have p := fst stateEnc encUnary
  have i := snd stateEnc encUnary
  have b := listGetDWithInput p.snd' i false
  have x := fst (encProd stateEnc encUnary) encUnary
  have eq := x.snd'.decide_eq' (snd _ _)
  exact listTabulate (g := fun (z : ℕ × Tape) i => (List.range z.1).map fun j =>
    decide (i = j) && z.2.getD i false) n
    (listTabulate (g := fun (z : (ℕ × Tape) × ℕ) j => decide (z.2 = j) && z.1.2.getD z.2 false)
      p.fst' (bool_and.comp (eq.prod (b.comp x))))

theorem query_time :
    ComputableInPolyTime (fun z : Data × Tape => query z.1 z.2)
      (encProd dataEnc keyEnc) dataEnc := by
  have x := fst dataEnc keyEnc
  have rhs := (listAppend encNat).comp (x.snd'.snd'.fst'.prod (replicate x.fst' (const 0)))
  have mat := (listAppend keyEnc).comp (x.snd'.snd'.snd'.prod
    (diagonal_time.comp (x.fst'.prod (snd _ _))))
  exact x.fst'.prod (x.snd'.fst'.prod (rhs.prod mat))

variable {oracle : Data → Bool}

theorem step_time (ht : ComputableInPolyTime oracle dataEnc encBool) :
    ComputableInPolyTime (fun q : Data × (ℕ × Tape) => step oracle q.1 q.2)
      (encProd dataEnc stateEnc) stateEnc := by
  have s := snd dataEnc stateEnc
  have trial := listSetWithInput encBool s.snd' s.fst' (const true)
  have ok := ht.comp (query_time.comp ((fst _ _).prod trial))
  exact (unary_succ.comp s.fst').prod (ok.ite trial s.snd')

theorem step_growth (z : Data) (s : ℕ × Tape) :
    (stateEnc (step oracle z s)).length ≤ (stateEnc s).length + 2 := by
  have h (xs : Tape) : (keyEnc xs).length = 3 * xs.length := by
    induction xs with
    | nil => simp [keyEnc]
    | cons b bs ih =>
      rw [keyEnc,length_encList,List.map_cons,List.sum_cons,← length_encList]
      change 2 * [b].length + 1 + (keyEnc bs).length = _
      rw [ih,List.length_cons]
      simp
      omega
  simp only [stateEnc,length_encProd,encUnary_apply,List.length_replicate,h,step]
  split
  · rw [List.length_set]; omega
  · omega

theorem run_time (ht : ComputableInPolyTime oracle dataEnc encBool) :
    ComputableInPolyTime (run oracle) dataEnc dataEnc := by
  have z := id' (encIn := dataEnc)
  have init : ComputableInPolyTime (fun x : Data => (0,List.replicate x.1 false))
      dataEnc stateEnc := (const 0).prod (replicate z.fst' (const false))
  have loop := iterateWith_of_bounded_growth (step := step oracle) z z.fst' init
    (step_time ht) (.const 2) step_growth
  exact query_time.comp (z.prod loop.snd')

#print axioms run_time
end WTAP.Frontier.Prune
