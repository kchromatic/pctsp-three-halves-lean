module

public import PCTSP.Stages

@[expose] public section

/-!
Although some identities use sums over all subsets, a merger history
has linear support. This statement concerns every valid forest and in
particular all intermediate and terminal states of both growths.
-/
namespace PCTSP
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] {g : Graph V E} {Q : Finset V}

theorem Scan.History.sizes {W : Finset V} {D : Finset E} {fam : Finset (Finset V)}
    (p : History g Q W D fam) (h : W.Nonempty) :
    fam.card + 1 ≤ 2 * W.card ∧ D.card + 1 ≤ W.card := by
  induction p with
  | start W _ =>
    have := card_pos.mpr h
    rw [card_singleton,card_empty]
    omega
  | @merge A B DA DB famA famB _ _ dis e cross ih jh =>
    have ha : A.Nonempty := cross.elim (fun h => ⟨_,h.1⟩) (fun h => ⟨_,h.1⟩)
    have hb : B.Nonempty := cross.elim (fun h => ⟨_,h.2⟩) (fun h => ⟨_,h.2⟩)
    obtain ⟨x,y⟩ := ih ha
    obtain ⟨u,v⟩ := jh hb
    rw [card_union_of_disjoint dis]
    have h1 := card_insert_le (A ∪ B) (famA ∪ famB)
    have h2 := card_insert_le e (DA ∪ DB)
    have h3 := card_union_le famA famB
    have h4 := card_union_le DA DB
    omega

variable [Fintype V]

theorem Growth.Forest.sizes (f : Forest g Q) :
    f.fam.card + f.P.card ≤ 2 * Fintype.card V ∧
    f.D.card + f.P.card ≤ Fintype.card V := by
  have hu : f.P.biUnion id = univ := by
    ext v
    exact ⟨fun _ => mem_univ _, fun _ => mem_biUnion.mpr (f.cover v)⟩
  have hd : (↑f.P : Set (Finset V)).PairwiseDisjoint id :=
    fun _ ha _ hb hn => f.disjoint ha hb hn
  have hh : (∑ A ∈ f.P, A.card) = Fintype.card V := by
    simpa [hu] using (card_biUnion hd).symm
  have units : f.P.card = ∑ _A ∈ f.P, (1:ℕ) := by simp
  constructor
  · refine (Nat.add_le_add_right (card_biUnion_le (t := f.famOf)) _).trans ?_
    rw [units, ← sum_add_distrib, ← hh, mul_sum]
    exact sum_le_sum fun A ha => ((f.hist A ha).sizes (f.nonempty A ha)).1
  · refine (Nat.add_le_add_right (card_biUnion_le (t := f.Dof)) _).trans ?_
    rw [units, ← sum_add_distrib, ← hh]
    exact sum_le_sum fun A ha => ((f.hist A ha).sizes (f.nonempty A ha)).2

end PCTSP
