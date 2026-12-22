module

public import Uniform.Frontier.Rank
public import Uniform.Frontier.Incidence

@[expose] public section


/-!
The cut table determines every orientation and the vertex permutation.
Prove the directed tree axioms, the existence of the common root and
transport of the original path system under this specific permutation.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time WTAP.Price WTAP.Undirected Finset
open scoped Classical

def depths (n : ℕ) (cs : List Tape) :=
  (List.range n).map fun v => (cs.filter fun a => a.getD v false).length

def parentBit (I : Input) (e : Fin I.e) : Bool :=
  (cutBits I.n (graph I.T) e.val).getD (I.T e false).val false

noncomputable section

abbrev Vertices (I : Input) := Fin (Fintype.card (Fin I.n))

def depth (I : Input) (v : Fin I.n) :=
  (univ.filter fun e => below I e v).card

theorem depths_spec (I : Input) :
    depths I.n (cutsTable I.n (graph I.T)) = List.ofFn (depth I) := by
  rw [depths,cutsTable_eq]
  apply Codec.tabulate
  intro v
  rw [← List.countP_eq_length_filter,List.countP_ofFn,depth]
  apply congrArg Finset.card
  ext e
  simp only [mem_filter,mem_univ,true_and,cutBits_spec]

theorem orientation (I : Input) (e : Fin I.e) :
    off I.T e (below I e) ∧ ¬ below I e (root I) ∧
    ¬ below I e (I.T e (parentBit I e)) ∧ below I e (I.T e (!(parentBit I e))) := by
  obtain ⟨ho,hn,hr⟩ := below_spec I e
  have he : parentBit I e = true ↔ below I e (I.T e false) := cutBits_spec _ _ _
  refine ⟨ho,hr,?_⟩
  cases h : parentBit I e
  · have no : ¬ below I e (I.T e false) := fun hyp => by simp [h] at he; exact he hyp
    exact ⟨no,by_contra (fun bad => hn (iff_of_false no bad))⟩
  · have yes := he.mp h
    exact ⟨fun bad => hn (iff_of_true yes bad),yes⟩

theorem deeper (I : Input) (e : Fin I.e) :
    depth I (I.T e (parentBit I e)) < depth I (I.T e (!(parentBit I e))) := by
  apply Finset.card_lt_card
  constructor
  · intro f hf
    have hu := (mem_filter.mp hf).2
    by_cases h : e = f
    · subst f
      exact ((orientation I e).2.2.1 hu).elim
    exact mem_filter.mpr ⟨mem_univ _,((oriented _ _ (parentBit I e)).mp
      ((orientation I f).1 e h)).mp hu⟩
  · intro inc
    exact (orientation I e).2.2.1 (mem_filter.mp (inc
      (mem_filter.mpr ⟨mem_univ e,(orientation I e).2.2.2⟩))).2

def perm (I : Input) : Fin I.n ≃ Vertices I :=
  Equiv.ofBijective (Root.code (depth I)) (Root.bijective _)

def tree (I : Input) : Tree (Vertices I) (Fin I.e) where
  src e := perm I (I.T e (parentBit I e))
  dst e := perm I (I.T e (!(parentBit I e)))
  down e := Root.number_mono (d := depth I) (.inl (deeper I e))
  single := (perm I).injective.comp (single_parent I.tree (root I) (below I)
    (parentBit I) (orientation I))

def tips (I : Input) (l : Fin I.l) (j : Bool) := perm I (I.ends l j)

theorem rooted_paths (I : Input) :
    Undirected.path I.T I.ends = Rooted.cutPath (tree I) (tips I) :=
  Undirected.path_eq I.tree (perm I) (tree I) (parentBit I) (fun _ => rfl) (fun _ => rfl) _

theorem common_root (I : Input) : ∀ v, Below (tree I) (perm I (root I)) v := by
  have hc : constant (fun v => Below (tree I) (perm I (root I)) (perm I v)) := by
    apply I.tree.connected
    intro e
    have hne : (tree I).dst e ≠ perm I (root I) := by
      intro he
      have hh : I.T e (!(parentBit I e)) = root I := (perm I).injective he
      exact (orientation I e).2.1 (hh ▸ (orientation I e).2.2.2)
    apply (oriented _ _ (parentBit I e)).mpr
    exact ⟨Below.down e, fun h => h.up hne rfl⟩
  intro v
  obtain ⟨w,rfl⟩ := (perm I).surjective v
  exact (hc (root I) w).mp .self

theorem root_zero (I : Input) : (perm I (root I)).val = 0 := by
  have hn := Fintype.card_pos_iff.mpr I.tree.vertex
  exact Nat.eq_zero_of_le_zero ((common_root I ⟨0,hn⟩).le)

#print axioms rooted_paths
#print axioms common_root
end
end WTAP.Frontier.Raw
