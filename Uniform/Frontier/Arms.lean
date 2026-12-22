module

public import Uniform.Frontier.LayoutTime

@[expose] public section


/-!
The bit table for each downward arm. An edge belongs to one arm when
its lower component contains that tip and excludes the opposite tip.
Both bits are zero when the two endpoints coincide.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time WTAP.Price

def armBit (a : Tape) (p : Ends) := a.getD p.1 false && !(a.getD p.2 false)

def armPair (cs : List Tape) (p : Ends) :=
  (cs.map fun c => armBit c p,cs.map fun c => armBit c p.swap)

def armAt (z : Tape × Tape) (j : Bool) := if j then z.2 else z.1

noncomputable section
open scoped Classical

def birth (I : Input) (l : Fin I.l) : Vertices I :=
  Rooted.lca (tree I) (common_root I) (tips I l)

theorem shore_spec (I : Input) (e : Fin I.e) (v : Fin I.n) :
    (cutBits I.n (graph I.T) e.val).getD v.val false = true ↔
      Below (tree I) ((tree I).dst e) (perm I v) := by
  let star := fun w : Fin I.n => fun j : Bool => if j then w else root I
  obtain ⟨ho,hn,hr⟩ := below_spec I e
  have h := Undirected.mem_path I.tree ho hn star v
  have out : ¬ Below (tree I) ((tree I).dst e) (perm I (root I)) := fun h =>
    ((tree I).down e).not_ge (h.le.trans (common_root I _).le)
  rw [cutBits_spec]
  rw [Undirected.path_eq I.tree (perm I) (tree I) (parentBit I)
    (fun _ => rfl) (fun _ => rfl) star,Rooted.cutPath,Finset.mem_filter] at h
  simpa [star,Undirected.same,Xor,out,hr] using h.symm

theorem birth_spec (I : Input) (l : Fin I.l) (v : Vertices I) :
    Below (tree I) v (birth I l) ↔
      Below (tree I) v (tips I l false) ∧ Below (tree I) v (tips I l true) :=
  Rooted.lca_iff _ _ _ _

theorem arm_spec (I : Input) (l : Fin I.l) (j : Bool) (e : Fin I.e) :
    (if (armAt (armPair (shores I) (label (I.ends l))) j).getD e.val false then
      (1 : ℝ) else 0) = Rooted.weight (tree I) (birth I l) (tips I l j) e := by
  have atSide (k : Bool) :
      (cutBits I.n (graph I.T) e.val).getD (I.ends l k).val false = true ↔
        Below (tree I) ((tree I).dst e) (tips I l k) := shore_spec I e _
  have test : (armAt (armPair (shores I) (label (I.ends l))) j).getD e.val false = true ↔
      Below (tree I) ((tree I).dst e) (tips I l j) ∧
        ¬ Below (tree I) ((tree I).dst e) (tips I l (!j)) := by
    cases j <;> simp only [armAt,armPair,shores,List.map_ofFn,tab_get,Function.comp_apply,
      Bool.false_eq_true,ite_false,ite_true,armBit,label,Prod.swap,Bool.and_eq_true,
      Bool.not_eq_true',← Bool.not_eq_true,atSide,Bool.not_false,Bool.not_true]
  have hb := birth_spec I l ((tree I).dst e)
  unfold Rooted.weight Rooted.shore
  cases j <;> simp only [Bool.not_false,Bool.not_true] at test
  all_goals split <;> split <;> split <;> first | (solve | simp) | (exfalso; tauto)

end

open Turing.MultiTapeTM ComputableInPolyTime

theorem armBit_time {γ : Type} {src : γ ↪ Tape} {a : γ → Tape} {p : γ → Ends}
    (ha : ComputableInPolyTime a src Compress.keyEnc)
    (hp : ComputableInPolyTime p src endsEnc) :
    ComputableInPolyTime (fun x => armBit (a x) (p x)) src encBool :=
  bool_and.comp ((listGetD_binary false ha hp.fst').prod
    (bool_not.comp (listGetD_binary (encA := encBool) false ha hp.snd')))

abbrev armEnc := encProd Compress.keyEnc Compress.keyEnc

theorem armPair_time : ComputableInPolyTime (fun z : List Tape × Ends => armPair z.1 z.2)
    (encProd Compress.keysEnc endsEnc) armEnc := by
  have cs := fst Compress.keysEnc endsEnc
  have p := (snd Compress.keysEnc endsEnc).comp (fst _ Compress.keyEnc)
  have a := snd (encProd Compress.keysEnc endsEnc) Compress.keyEnc
  have one := mapWithInput (f := fun z : List Tape × Ends => fun c => armBit c z.2)
    cs (armBit_time a p)
  have two := mapWithInput (f := fun z : List Tape × Ends => fun c => armBit c z.2.swap)
    cs (armBit_time a (p.snd'.prod p.fst'))
  exact one.prod two

#print axioms arm_spec
#print axioms armPair_time
end WTAP.Frontier.Raw
