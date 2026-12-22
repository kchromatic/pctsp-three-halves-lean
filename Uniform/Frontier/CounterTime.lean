module

public import Uniform.Frontier.Counters

@[expose] public section


/-!
Cost of generating the counter grid at all edge and visit pairs.
The only summations range over the actual piece list.
-/
namespace WTAP.Frontier.ScheduleData
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

abbrev countEnc := encProd encNat (encProd encNat encNat)

section
variable {γ : Type} {src : γ ↪ Tape} {r : γ → Row} {e i : γ → ℕ} {rs : γ → List Row}
    (hr : ComputableInPolyTime r src rowEnc) (he : ComputableInPolyTime e src encUnary)
    (hi : ComputableInPolyTime i src encUnary) (hs : ComputableInPolyTime rs src (encList rowEnc))

include he
include hr in
theorem retained_time : ComputableInPolyTime (fun z => retained (r z) (e z)) src encNat := by
  have t := hr.snd'.snd'.snd'.snd'
  have a := listGetDWithInput t.fst'.snd' he false
  have b := listGetDWithInput t.snd'.snd' he false
  exact (bool_or.comp (a.prod b)).ite hr.snd'.fst' (const 0)

include hr in
theorem whenAt_time : ComputableInPolyTime (fun z => whenAt (r z) (e z)) src encUnary := by
  have t := hr.snd'.snd'.snd'.snd'
  have h := listGetDWithInput hr.snd'.snd'.fst'.snd' he false
  exact h.ite t.fst'.fst' t.snd'.fst'

include hs
theorem amounts_time {test : γ → Row → Bool}
    (ht : ComputableInPolyTime (fun z : γ × Row => test z.1 z.2) (encProd src rowEnc) encBool) :
    ComputableInPolyTime (fun z => amounts (rs z) (e z) (test z)) src encNat :=
  binary_sum.comp (mapWithInput (f := fun z r => if test z r then retained r (e z) else 0)
    hs (ht.ite (retained_time (snd _ _) (he.comp (fst _ _))) (const 0)))

include hi
theorem counts_time :
    ComputableInPolyTime (fun z => counts (rs z) (e z) (i z)) src countEnc := by
  have p := fst src rowEnc
  have a := snd src rowEnc
  have t := whenAt_time a (he.comp p)
  have k := hi.comp p
  have u := amounts_time he hs (test := fun z r => decide (r.2.2.1.1 = i z))
    (a.snd'.snd'.fst'.fst'.decide_eq' k)
  have v := amounts_time he hs (test := fun z r => decide (whenAt r (e z) = i z))
    (t.decide_eq' k)
  have w := amounts_time he hs (test := fun z r => decide (whenAt r (e z) < i z))
    (unary_lt.comp (t.prod k))
  exact u.prod (v.prod w)
end

def vertices (x : Context) := x.1.1.1.length

def counters (x : Context) :=
  (List.range (edges x.1)).map fun e =>
    (List.range (vertices x)).map (counts x.2.2 e)

theorem vertices_time : ComputableInPolyTime vertices contextEnc encUnary :=
  (length_list encUnary).comp (id' (encIn := contextEnc)).fst'.fst'.fst'

theorem counters_time :
    ComputableInPolyTime counters contextEnc (encList (encList countEnc)) := by
  have p := fst contextEnc encUnary
  have q := fst (encProd contextEnc encUnary) encUnary
  have e := snd contextEnc encUnary
  have h := counts_time (e.comp q) (snd _ _) ((p.comp q).snd'.snd')
  exact listTabulate (g := fun z : Context => fun k =>
    (List.range (vertices z)).map (counts z.2.2 k))
    (edges_time (id' (encIn := contextEnc)).fst')
    (listTabulate (g := fun z : Context × ℕ => counts z.1.2.2 z.2) (vertices_time.comp p) h)

theorem vertices_spec (I : Input) : vertices (context I.raw) = I.N := by
  simp only [vertices,context,Raw.prepare_spec,Raw.labels,List.length_ofFn,Input.N,Fintype.card_fin]

theorem counters_spec (I : Input) : counters (context I.raw) =
    List.ofFn (fun e => List.ofFn (fun i => triple ((table I).counts e i))) := by
  have hed : edges (context I.raw).1 = I.e := edges_eq I
  rw [counters,vertices_spec,hed]
  apply Codec.tabulate
  intro e
  exact Codec.tabulate (counts_spec I e)

theorem raw_counters_time :
    ComputableInPolyTime (counters ∘ context) encBits (encList (encList countEnc)) :=
  counters_time.comp context_time

#print axioms counters_spec
#print axioms raw_counters_time
end WTAP.Frontier.ScheduleData
