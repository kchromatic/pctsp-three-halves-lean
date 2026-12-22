module

public import Uniform.Frontier.ProjectLaw

@[expose] public section


/-!
Project and merge in polynomial time. Each distinct output mask causes at
most one scan of the input weights. No loop over all possible masks occurs.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

theorem imageMask_time : ComputableInPolyTime (fun x : List Tape × Tape => imageMask x.1 x.2)
    (encProd keysEnc keyEnc) keyEnc := by
  exact mapWithInput (f := fun z : List Tape × Tape => fun r => !Masks.miss r z.2)
    (fst keysEnc keyEnc) (bool_not.comp (Masks.miss_time.comp ((snd _ _).prod (fst _ _).snd')))

theorem massAt_time : ComputableInPolyTime (fun x : Data × Tape => massAt x.1 x.2)
    (encProd tableEnc keyEnc) encRat := by
  have t := fst tableEnc keyEnc
  have n := (length_list encRat).comp t.snd'
  have x := fst (encProd tableEnc keyEnc) encUnary
  have i := snd (encProd tableEnc keyEnc) encUnary
  have k := listGetDWithInput (t.fst'.comp x) i []
  have q := listGetDWithInput (t.snd'.comp x) i 0
  have h := k.decide_eq' ((snd tableEnc keyEnc).comp x)
  exact rat_sum.comp (listTabulate (g := fun z : Data × Tape => fun j =>
    if decide (z.1.1.getD j [] = z.2) then z.1.2.getD j 0 else 0)
    n (h.ite q (const 0)))

theorem merge_time : ComputableInPolyTime merge tableEnc tableEnc := by
  have keys := (fst keysEnc wEnc).dedup
  exact keys.prod (mapWithInput (f := massAt) keys massAt_time)

theorem project_time : ComputableInPolyTime (fun x : List Tape × Data => project x.1 x.2)
    (encProd keysEnc tableEnc) tableEnc := by
  have rs := fst keysEnc tableEnc
  have t := snd keysEnc tableEnc
  have ks := mapWith (f := fun z : List Tape × Tape => imageMask z.1 z.2)
    imageMask_time rs t.fst'
  exact merge_time.comp (ks.prod t.snd')

#print axioms project_time
end WTAP.Frontier.Codec
