module

public import Uniform.Frontier.FloodTime

@[expose] public section


/-!
For each tree edge, compute the component away from vertex zero.
Its incidence vector can be shared by all links and used to orient the tree.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time WTAP.Undirected

def cutBits (n : ℕ) (es : Edges) (i : ℕ) :=
  (flood es i n 0).map Bool.not

def cutsTable (n : ℕ) (es : Edges) :=
  (List.range es.length).map (cutBits n es)

def root (I : Input) : Fin I.n :=
  ⟨0,by obtain ⟨v⟩ := I.tree.vertex; exact Nat.zero_lt_of_lt v.isLt⟩

def below (I : Input) (e : Fin I.e) (v : Fin I.n) :=
  v ∉ reach I.T e (root I) (Fintype.card (Fin I.n))

theorem below_spec (I : Input) (e : Fin I.e) :
    off I.T e (below I e) ∧ ¬ same (below I e) (I.T e) ∧ ¬ below I e (root I) := by
  have inv : off I.T e (below I e) :=
    fun f hf => not_congr (reach_off I.T e (root I) f hf)
  have out : ¬ below I e (root I) := fun h => h (reach_start I.T e (root I) _)
  refine ⟨inv,crossing I.tree inv ?_,out⟩
  intro con
  obtain ⟨S,ho,hc⟩ := I.tree.minimal e
  apply hc
  have sameRoot (v) : S (root I) ↔ S v :=
    reach_invariant I.T e (root I) ho _ v
      (by_contra fun h => out ((con _ v).mpr h))
  exact fun v w => (sameRoot v).symm.trans (sameRoot w)

theorem cutBits_length (I : Input) (e : Fin I.e) :
    (cutBits I.n (graph I.T) e.val).length = I.n := by
  rw [cutBits,List.length_map]
  exact (flood_spec I.T e (root I)).1

theorem cutBits_spec (I : Input) (e : Fin I.e) (v : Fin I.n) :
    (cutBits I.n (graph I.T) e.val).getD v.val false = true ↔ below I e v := by
  have h := flood_spec I.T e (root I)
  have hv := v.isLt.trans_eq h.1.symm
  have get := h.2 v
  rw [List.getD_eq_getElem _ _ hv] at get
  have hlen := cutBits_length I e
  unfold cutBits at hlen ⊢
  rw [List.getD_eq_getElem _ _ (v.isLt.trans_eq hlen.symm),
    List.getElem_map,Bool.not_eq_true',below,← get]
  simp [root]

theorem cutsTable_eq (I : Input) :
    cutsTable I.n (graph I.T) =
      List.ofFn (fun e : Fin I.e => cutBits I.n (graph I.T) e.val) := by
  rw [cutsTable,show (graph I.T).length = I.e from List.length_ofFn]
  exact Codec.tabulate fun _ => rfl

open Turing.MultiTapeTM ComputableInPolyTime

theorem cutsTable_time : ComputableInPolyTime (fun x : ℕ × Edges => cutsTable x.1 x.2)
    (encProd encUnary edgesEnc) Compress.keysEnc := by
  have x := fst (encProd encUnary edgesEnc) encUnary
  have i := snd (encProd encUnary edgesEnc) encUnary
  have floodBits := flood_time x.snd' i x.fst' (const 0)
  have marks := (bits_encList_polyTime encBool).1.comp floodBits
  have b := (ComputableInPolyTime.map bool_not).comp marks
  exact listTabulate (g := fun z : ℕ × Edges => cutBits z.1 z.2)
    ((length_list endsEnc).comp (snd _ _)) b

#print axioms below_spec
#print axioms cutBits_spec
#print axioms cutsTable_time
end WTAP.Frontier.Raw
