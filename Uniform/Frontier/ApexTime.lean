module

public import Uniform.Frontier.Apex
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

@[expose] public section


/-!
Cost of evaluating lowest common ancestors, both arm masks and link ranks.
Each array is returned in original link order.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

abbrev tablesEnc := encProd (encList rankedEnc) keysEnc

theorem candidate_time {γ : Type} {src : γ ↪ Tape} {p q : γ → Ends} {c : γ → Tape}
    (hp : ComputableInPolyTime p src endsEnc) (hc : ComputableInPolyTime c src keyEnc)
    (hq : ComputableInPolyTime q src rankedEnc) :
    ComputableInPolyTime (fun x => candidate (p x) (c x) (q x)) src encUnary := by
  have a := listGetD_binary (encA := encBool) false hc hp.fst'
  have b := listGetD_binary (encA := encBool) false hc hp.snd'
  exact (bool_and.comp (a.prod b)).ite hq.snd' (const 0)

theorem apex_time : ComputableInPolyTime
    (fun z : (Edges × List Tape) × Ends => apex z.1.1 z.1.2 z.2)
    (encProd tablesEnc endsEnc) encUnary := by
  have t := fst tablesEnc endsEnc
  have z := fst (encProd tablesEnc endsEnc) encUnary
  have i := snd (encProd tablesEnc endsEnc) encUnary
  have c := listGetDWithInput (t.snd'.comp z) i []
  have q := listGetDWithInput (t.fst'.comp z) i (0,0)
  have f := candidate_time z.snd' c q
  exact (unary_foldl_max 0).comp
    (listTabulate (g := fun w : (Edges × List Tape) × Ends => fun j =>
      candidate w.2 (w.1.2.getD j []) (w.1.1.getD j (0,0)))
      ((length_list rankedEnc).comp t.fst') f)

abbrev Profile := List ℕ × List ℕ × List (Tape × Tape)
abbrev profileEnc := encProd scoresEnc (encProd scoresEnc (encList armEnc))

def profile (ds : Edges) (cs : List Tape) (ls : Edges) : Profile :=
  let births := ls.map (apex ds cs)
  (births,ranks births,ls.map (armPair cs))

theorem profile_time : ComputableInPolyTime
    (fun z : (Edges × List Tape) × Edges => profile z.1.1 z.1.2 z.2)
    (encProd tablesEnc edgesEnc) profileEnc := by
  have t := fst tablesEnc edgesEnc
  have es := snd tablesEnc edgesEnc
  have b := mapWith (f := fun z : (Edges × List Tape) × Ends =>
    apex z.1.1 z.1.2 z.2) apex_time t es
  have arms := mapWith (f := fun z : List Tape × Ends => armPair z.1 z.2) armPair_time t.snd' es
  exact b.prod ((ranks_time.comp b).prod arms)

#print axioms profile_time
end WTAP.Frontier.Raw
