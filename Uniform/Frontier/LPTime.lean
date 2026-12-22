module

public import Uniform.Frontier.LPMatrix

@[expose] public section


/-!
Cost of generating the complementary bit matrix. The joins are scans
over explicit lists. Equality of piece identifiers is equality of a
unary link address and a binary right endpoint.
-/
namespace WTAP.Frontier.ScheduleData
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

abbrev addressEnc := encProd encUnary encUnary

theorem addresses_time : ComputableInPolyTime addresses contextEnc (encList addressEnc) := by
  have es := range.comp (edges_time (id' (encIn := contextEnc)).fst')
  have ns := range.comp vertices_time
  have a := snd contextEnc encUnary
  exact flatMapWithInput (f := fun z e => (List.range (vertices z)).map (Prod.mk e)) es
    (mapWithInput (f := fun z i => (z.2,i)) (ns.comp (fst _ _))
      ((a.comp (fst _ _)).prod (snd _ _)))

theorem slots_time : ComputableInPolyTime slots rowEnc (encList slotEnc) := by
  have t := (id' (encIn := rowEnc)).snd'.snd'
  have sn := cons slotEnc
  have d := sn.comp (t.snd'.snd'.snd'.prod (const []))
  have c := sn.comp (t.snd'.snd'.fst'.prod d)
  have b := sn.comp (t.snd'.fst'.prod c)
  exact sn.comp (t.fst'.prod b)

theorem complement_time : ComputableInPolyTime (fun z : Address × Slot => complement z.1 z.2)
    (encProd addressEnc slotEnc) encBool := by
  have a := fst addressEnc slotEnc
  have s := snd addressEnc slotEnc
  have h := unary_le.comp (a.snd'.prod s.fst')
  exact bool_not.comp (bool_and.comp (h.prod (listGetDWithInput s.snd' a.fst' false)))

theorem budget_time : ComputableInPolyTime (fun z : Context × Row => budget z.1 z.2)
    (encProd contextEnc rowEnc) Compress.keyEnc := by
  have x := fst contextEnc rowEnc
  have row := snd contextEnc rowEnc
  have other := snd (encProd contextEnc rowEnc) rowEnc
  have eq := (row.fst'.comp (fst _ _)).decide_eq' other.fst'
  have u := flatMapWithInput (f := fun z : Context × Row => fun q : Row =>
    List.replicate 4 (decide (z.2.1 = q.1))) x.snd'.snd' (replicate (const 4) eq)
  have v := (length_list addressEnc).comp (addresses_time.comp x)
  exact (listAppend encBool).comp (u.prod (replicate v (const false)))

theorem request_time : ComputableInPolyTime (fun z : Context × Address => request z.1 z.2)
    (encProd contextEnc addressEnc) Compress.keyEnc := by
  have x := fst contextEnc addressEnc
  have a := snd contextEnc addressEnc
  have u := flatMapWithInput (f := fun z : Context × Address => fun r =>
    (slots r).map (complement z.2)) x.snd'.snd'
      (mapWith (f := fun z : Address × Slot => complement z.1 z.2)
        complement_time (a.comp (fst _ _)) (slots_time.comp (snd _ _)))
  have v := mapWithInput (f := fun z : Context × Address => fun b => decide (b = z.2))
    (addresses_time.comp x) ((snd _ _).decide_eq' (a.comp (fst _ _)))
  exact (listAppend encBool).comp (u.prod v)

theorem matrix_time : ComputableInPolyTime matrix contextEnc Compress.keysEnc :=
  (listAppend Compress.keyEnc).comp ((mapWithInput (f := budget)
    (id' (encIn := contextEnc)).snd'.snd' budget_time).prod
      (mapWithInput (f := request) addresses_time request_time))

theorem raw_matrix_time : ComputableInPolyTime (matrix ∘ context) encBits Compress.keysEnc :=
  matrix_time.comp context_time

#print axioms raw_matrix_time
end WTAP.Frontier.ScheduleData
