module

public import Uniform.Frontier.Cuts

@[expose] public section


/-!
The cut vector is computed once per tree edge. One XOR of endpoint
memberships gives the corresponding bit for each labelled link.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time

def crosses (a : Tape) (p : Ends) := a.getD p.1 false ^^ a.getD p.2 false
def row (ls : List Link) (a : Tape) := ls.map fun z => crosses a z.1

def incidence (d : Data) : List Tape :=
  (cutsTable d.1 d.2.2.2.1).map (row d.2.2.2.2)

def paths (x : Tape) := incidence (parse x).1

theorem crosses_spec (I : Input) (e : Fin I.e) (j : Fin I.l) :
    crosses (cutBits I.n (graph I.T) e.val) (label (I.ends j)) = true ↔
      e ∈ Undirected.path I.T I.ends j := by
  obtain ⟨ho,hn,_⟩ := below_spec I e
  rw [Undirected.mem_path I.tree ho hn,Undirected.same,← cutBits_spec,← cutBits_spec]
  have xor (x y : Bool) : (x ^^ y) = true ↔ ¬ (x = true ↔ y = true) := by
    cases x <;> cases y <;> decide
  exact xor _ _

theorem ofFn_outLab {α : Type} {k : ℕ} (f : Fin k → α) :
    List.ofFn (fun i => f (outLab k i)) = List.ofFn f := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact congrArg f (Fin.ext rfl)

theorem row_spec (I : Input) (e : Fin I.e) :
    row (data I).2.2.2.2 (cutBits I.n (graph I.T) e.val) =
      Codec.incidence (outLab I.l) (Undirected.path I.T I.ends) e := by
  let : DecidableEq (Fin I.e) := fun u v => Classical.propDecidable (u = v)
  rw [row,data,List.map_ofFn,Codec.incidence]
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_ofFn,List.getElem_ofFn]
  apply Bool.eq_iff_iff.mpr
  exact (crosses_spec I e ⟨i,by simpa using hi⟩).trans (@decide_eq_true_iff _ _).symm

theorem incidence_spec (I : Input) :
    incidence (data I) = Codec.rows (outLab I.l) (Undirected.path I.T I.ends) (outLab I.e) := by
  change (cutsTable I.n (graph I.T)).map (row (data I).2.2.2.2) = _
  rw [cutsTable_eq,List.map_ofFn,Codec.rows,
    ofFn_outLab (Codec.incidence (outLab I.l) (Undirected.path I.T I.ends))]
  exact congrArg List.ofFn (funext (row_spec I))

theorem paths_spec (I : Input) :
    paths I.raw = Codec.rows (outLab I.l) (Undirected.path I.T I.ends) (outLab I.e) := by
  rw [paths,parse_eq]
  exact incidence_spec I

open Turing.MultiTapeTM ComputableInPolyTime

theorem crosses_time {γ : Type} {src : γ ↪ Tape} {a : γ → Tape} {p : γ → Ends}
    (ha : ComputableInPolyTime a src Compress.keyEnc)
    (hp : ComputableInPolyTime p src endsEnc) :
    ComputableInPolyTime (fun x => crosses (a x) (p x)) src encBool :=
  bool_xor.comp ((listGetD_binary false ha hp.fst').prod (listGetD_binary false ha hp.snd'))

theorem row_time : ComputableInPolyTime (fun z : List Link × Tape => row z.1 z.2)
    (encProd (encList linkEnc) Compress.keyEnc) Compress.keyEnc := by
  have ls := fst (encList linkEnc) Compress.keyEnc
  exact mapWithInput (f := fun z : List Link × Tape => fun p => crosses z.2 p.1)
    ls (crosses_time (fst _ _).snd' (snd _ linkEnc).fst')

theorem incidence_time : ComputableInPolyTime incidence dataEnc Compress.keysEnc := by
  have d := id' (encIn := dataEnc)
  have cuts := cutsTable_time.comp (d.fst'.prod d.snd'.snd'.snd'.fst')
  exact mapWith (f := fun z : List Link × Tape => row z.1 z.2) row_time
    d.snd'.snd'.snd'.snd' cuts

theorem paths_time : ComputableInPolyTime paths encBits Compress.keysEnc :=
  incidence_time.comp parse_time.fst'

#print axioms paths_spec
#print axioms paths_time
end WTAP.Frontier.Raw
