module

public import Uniform.Frontier.Output

@[expose] public section


/-!
Cost of parsing the packed WTAP strings. All lengths and offsets use
unary arithmetic. Denominators and numerators stay binary throughout.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

theorem count_time : ComputableInPolyTime count keyEnc encUnary :=
  (idxOf encBool).comp (id'.prod (const false))

theorem rest_time : ComputableInPolyTime rest keyEnc keyEnc :=
  listDropWithInput id' (unary_succ.comp count_time)

theorem links_time : ComputableInPolyTime links encBits encUnary :=
  count_time.comp (rest_time.comp (rest_time.comp (bits_encList_polyTime encBool).1))

theorem value_time : ComputableInPolyTime value keyEnc encNat :=
  bitsToNat.comp (bits_encList_polyTime encBool).2

theorem readRows_time {α : Type} {enc : α ↪ Tape} {l h k d : α → ℕ} {b : α → Tape}
    (hl : ComputableInPolyTime l enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hd : ComputableInPolyTime d enc encNat)
    (hb : ComputableInPolyTime b enc keyEnc) :
    ComputableInPolyTime (fun x => readRows (l x) (h x) (k x) (d x) (b x)) enc tableEnc := by
  have x := fst enc encUnary
  have w := (unary_add.comp (hl.prod hk)).comp x
  have row := listDropWithInput (hb.comp x) (unary_mul.comp ((snd enc encUnary).prod w))
  have keys := (takeUnary encBool).comp (row.prod (hl.comp x))
  have ns := (takeUnary encBool).comp ((listDropWithInput row (hl.comp x)).prod (hk.comp x))
  have num := rat_natCast.comp (value_time.comp ns)
  have wt := rat_div.comp (num.prod (rat_natCast.comp (hd.comp x)))
  exact (listTabulate (g := fun a j => ((b a).drop (j * (l a + k a))).take (l a))
    hh keys).prod (listTabulate (g := fun a j =>
      (value ((((b a).drop (j * (l a + k a))).drop (l a)).take (k a)) : ℚ) / d a) hh wt)

theorem read_time : ComputableInPolyTime (fun x : ℕ × Tape => read x.1 x.2)
    (encProd encUnary encBits) tableEnc := by
  have l := fst encUnary encBits
  have x := (bits_encList_polyTime encBool).1.comp (snd encUnary encBits)
  have k := count_time.comp x
  have r := rest_time.comp x
  have d := value_time.comp ((takeUnary encBool).comp (r.prod k))
  have a := listDropWithInput r k
  exact readRows_time l (count_time.comp a) k d (rest_time.comp a)

#print axioms read_time
end WTAP.Frontier.Codec
