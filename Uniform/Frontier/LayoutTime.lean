module

public import Uniform.Frontier.Layout

@[expose] public section


/-!
Cost of producing the rooted tables. Endpoints in the original records
use binary addresses. Their new ranks are bounded by the vertex count,
so later stages can use them as unary addresses.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

abbrev rankedEnc := encProd encUnary encUnary
abbrev layoutEnc := encProd scoresEnc (encProd (encList rankedEnc)
  (encProd (encList rankedEnc) (encProd wEnc keysEnc)))

variable {γ : Type} {src : γ ↪ Tape} {ns : γ → List ℕ}
    {cs : γ → List Tape} {p : γ → Ends} {es : γ → Edges}

theorem depths_time : ComputableInPolyTime (fun x : ℕ × List Tape => depths x.1 x.2)
    (encProd encUnary keysEnc) scoresEnc := by
  have x := fst (encProd encUnary keysEnc) encUnary
  have v := snd (encProd encUnary keysEnc) encUnary
  have selected := filterWithInput (test := fun z : (ℕ × List Tape) × ℕ =>
    fun a : Tape => a.getD z.2 false) x.snd'
    (listGetDWithInput (snd _ keyEnc) (v.comp (fst _ _)) false)
  exact listTabulate (g := fun z : ℕ × List Tape => fun i =>
    (z.2.filter fun a => a.getD i false).length) (fst _ _) ((length_list keyEnc).comp selected)

theorem relabel_time (hn : ComputableInPolyTime ns src scoresEnc)
    (hp : ComputableInPolyTime p src endsEnc) :
    ComputableInPolyTime (fun x => relabel (ns x) (p x)) src rankedEnc :=
  (listGetD_binary 0 hn hp.fst').prod (listGetD_binary 0 hn hp.snd')

theorem direct_time {c : γ → Tape} (hn : ComputableInPolyTime ns src scoresEnc)
    (hc : ComputableInPolyTime c src keyEnc) (hp : ComputableInPolyTime p src endsEnc) :
    ComputableInPolyTime (fun x => direct (ns x) (c x) (p x)) src rankedEnc := by
  have q := relabel_time hn hp
  exact (listGetD_binary (encA := encBool) false hc hp.fst').ite (q.snd'.prod q.fst') q

theorem arcs_time (hn : ComputableInPolyTime ns src scoresEnc)
    (hc : ComputableInPolyTime cs src keysEnc) (he : ComputableInPolyTime es src edgesEnc) :
    ComputableInPolyTime (fun x => arcs (ns x) (cs x) (es x)) src (encList rankedEnc) := by
  have x := fst src encUnary
  have i := snd src encUnary
  have dir := direct_time (hn.comp x) (listGetDWithInput (hc.comp x) i [])
    (listGetDWithInput (he.comp x) i (0,0))
  exact listTabulate (g := fun z j => direct (ns z) ((cs z).getD j []) ((es z).getD j (0,0)))
    ((length_list endsEnc).comp he) dir

theorem layout_time : ComputableInPolyTime layout dataEnc layoutEnc := by
  have d := id' (encIn := dataEnc)
  have es := d.snd'.snd'.snd'.fst'
  have ls := d.snd'.snd'.snd'.snd'
  have c := cutsTable_time.comp (d.fst'.prod es)
  have labels := ranks_time.comp (depths_time.comp (d.fst'.prod c))
  have ts := mapWithInput (f := fun z : Data => fun p : Link =>
    relabel (ranks (depths z.1 (cutsTable z.1 z.2.2.2.1))) p.1) ls
    (relabel_time (labels.comp (fst _ _)) (snd _ linkEnc).fst')
  have qs := (ComputableInPolyTime.map (snd endsEnc encRat)).comp ls
  exact labels.prod ((arcs_time labels c es).prod (ts.prod (qs.prod c)))

theorem orientInput_time : ComputableInPolyTime orientInput encBits layoutEnc :=
  layout_time.comp parse_time.fst'

#print axioms orientInput_time
end WTAP.Frontier.Raw
