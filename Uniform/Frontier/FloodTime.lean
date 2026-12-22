module

public import Uniform.Frontier.Flood

@[expose] public section


/-!
Cost of one undirected search. An iteration reads each eligibility bit
and the two binary vertex labels from the explicit table. No label is
used as an unbounded unary loop count.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

abbrev edgesEnc := encList endsEnc
abbrev searchEnc := encProd edgesEnc encUnary

variable {γ : Type} {src : γ ↪ Tape} {a : γ → Tape} {v e n : γ → ℕ}
    {p : γ → Ends} {es : γ → Edges}

theorem touch_time (ha : ComputableInPolyTime a src keyEnc)
    (hv : ComputableInPolyTime v src encNat) (hp : ComputableInPolyTime p src endsEnc) :
    ComputableInPolyTime (fun x => touch (a x) (v x) (p x)) src encBool := by
  have b := bool_and.comp ((listGetD_binary false ha hp.fst').prod (hp.snd'.decide_eq' hv))
  have c := bool_and.comp ((listGetD_binary false ha hp.snd').prod (hp.fst'.decide_eq' hv))
  exact bool_or.comp (b.prod c)

theorem stepAt_time (hs : ComputableInPolyTime es src edgesEnc)
    (he : ComputableInPolyTime e src encUnary) (ha : ComputableInPolyTime a src keyEnc)
    (hv : ComputableInPolyTime v src encUnary) :
    ComputableInPolyTime (fun x => stepAt (es x) (e x) (a x) (v x)) src encBool := by
  have x := fst src encUnary
  have i := snd src encUnary
  have ends := listGetDWithInput (hs.comp x) i (0,0)
  have allow := bool_not.comp (i.decide_eq' (he.comp x))
  have adjacent := touch_time (ha.comp x) (unary_to_binary.comp (hv.comp x)) ends
  have more := anyWithInput (test := fun z j =>
    !(decide (j = e z)) && touch (a z) (v z) ((es z).getD j (0,0)))
    (range.comp ((length_list endsEnc).comp hs)) (bool_and.comp (allow.prod adjacent))
  exact bool_or.comp ((listGetDWithInput ha hv false).prod more)

theorem expand_time : ComputableInPolyTime
    (fun z : (Edges × ℕ) × Tape => expand z.1.1 z.1.2 z.2)
    (encProd searchEnc encBits) encBits := by
  have par := fst searchEnc encBits
  have bits := (bits_encList_polyTime encBool).1.comp (snd searchEnc encBits)
  have x := fst (encProd searchEnc encBits) encUnary
  have h := stepAt_time (par.fst'.comp x) (par.snd'.comp x) (bits.comp x) (snd _ _)
  exact (bits_encList_polyTime encBool).2.comp
    (listTabulate (g := fun z : (Edges × ℕ) × Tape => stepAt z.1.1 z.1.2 z.2)
      ((length_list encBool).comp bits) h)

theorem start_time (hn : ComputableInPolyTime n src encUnary)
    (hv : ComputableInPolyTime v src encNat) :
    ComputableInPolyTime (fun x => start (n x) (v x)) src encBits := by
  have i := unary_to_binary.comp (snd src encUnary)
  exact (bits_encList_polyTime encBool).2.comp (listTabulate (g := fun z i => decide (i = v z))
    hn (i.decide_eq' (hv.comp (fst _ _))))

theorem flood_time (hs : ComputableInPolyTime es src edgesEnc)
    (he : ComputableInPolyTime e src encUnary) (hn : ComputableInPolyTime n src encUnary)
    (hv : ComputableInPolyTime v src encNat) :
    ComputableInPolyTime (fun x => flood (es x) (e x) (n x) (v x)) src encBits := by
  exact iterateWith_of_bounded_growth (step := fun z : Edges × ℕ => expand z.1 z.2)
    (hs.prod he) hn (start_time hn hv) expand_time (.const 0)
    (fun z state => (expand_length (es z) (e z) state).le)

#print axioms flood_time
end WTAP.Frontier.Raw
