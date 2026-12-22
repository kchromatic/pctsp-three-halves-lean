module

public import PCTSP.Model

@[expose] public section

namespace PCTSP.Model
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Equality of parities on all cuts. -/
def Join (g : Graph V E) (T : Finset V) (J : Finset E) : Prop :=
  ∀ S : Finset V, (J ∩ g.cut S).card % 2 = (T ∩ S).card % 2

abbrev JoinSpace (g : Graph V E) (T : Finset V) := { J : Finset E // Join g T J }

def passages (g : Graph V E) (T : Finset V) (S : Finset V) (j : JoinSpace g T) :=
  (j.val ∩ g.cut S).card / 2

def length (g : Graph V E) (T : Finset V) (l : E → ℚ) (j : JoinSpace g T) :=
  cost l (ind j.val)

/-- Fractional join polyhedron comparison (Edmonds–Johnson) as an explicit
property of the graph and its terminal set. -/
def JoinDomination (g : Graph V E) (T : Finset V) : Prop :=
  ∀ z : E → ℚ, (∀ e, 0 ≤ z e) → (∀ S, oddCut T S → 1 ≤ mass z (g.cut S)) →
    ∀ l : E → ℚ, (∀ e, 0 ≤ l e) →
      ∃ j : JoinSpace g T, length g T l j ≤ cost l z

omit [Fintype E] in
lemma mass_ind (J H : Finset E) : mass (ind J) H = (J ∩ H).card := by
  simp [mass,ind,Finset.sum_boole,inter_comm]

lemma cost_ind (c : E → ℚ) (H : Finset E) :
    cost c (ind H) = ∑ e ∈ H, c e := by
  simp [cost,ind,← sum_filter]

lemma twice_passages {g : Graph V E} {T S : Finset V} (j : JoinSpace g T)
    (hs : Disjoint S T) :
    mass (ind j.val) (g.cut S) = 2 * (passages g T S j : ℚ) := by
  have h := j.property S
  rw [disjoint_iff_inter_eq_empty.mp hs.symm,card_empty] at h
  rw [mass_ind]
  unfold passages
  exact_mod_cast (show (j.val ∩ g.cut S).card = 2 * ((j.val ∩ g.cut S).card / 2) by omega)

lemma Join.even {g : Graph V E} {T : Finset V} {J : Finset E} [Fintype V]
    (hj : Join g T J) : Even T.card := by
  have h := hj univ
  have hcut : g.cut univ = ∅ := by ext; simp [Graph.cut]
  simpa [hcut,Nat.even_iff,eq_comm] using h

lemma both_shores [Fintype V] {T S : Finset V} (ht : Even T.card) (h : oddCut T S) :
    oddCut T Sᶜ := by
  have ho : T ∩ Sᶜ = T \ S := by ext; simp
  have hi := card_sdiff_add_card_inter T S
  rw [Nat.even_iff] at ht
  simp only [oddCut,ho,Nat.odd_iff] at h ⊢
  omega

omit [DecidableEq E] in
lemma compl_cut [Fintype V] (g : Graph V E) (S : Finset V) : g.cut Sᶜ = g.cut S := by
  ext; simp [Graph.cut,and_comm,or_comm]

end PCTSP.Model
