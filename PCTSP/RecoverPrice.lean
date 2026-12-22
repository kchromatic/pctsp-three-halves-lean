module

public import PCTSP.Oracle
public import PCTSP.Protected

@[expose] public section

/-! # The protected-tree algorithm with the actual restricted price LP -/
namespace PCTSP.Recovery
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {g : Graph V E} {T : Finset V} {D H J : Finset E} {l : E → ℚ}
  {U : Finset (Finset V)} {d : Finset V → ℚ} {oracle : Finset E → ℚ}

private theorem tree_join (hspan : Spans g D) (he : Even T.card) :
    ∃ J ⊆ D, Join g T J := by
  apply EJ.prune
  intro S hs
  apply hspan
  · by_contra hn
    simp [oddCut,not_nonempty_iff_eq_empty.mp hn] at hs
  · intro h
    subst S
    exact (Nat.not_odd_iff_even.mpr he) (by simpa [oddCut] using hs)

omit [Fintype V] in
private theorem free_super (hi : Inside g U l D) (hs : D ⊆ H) : Inside g U l H := by
  intro C hc S h hn
  obtain ⟨e,he,h'⟩ := hi C hc S h hn
  exact ⟨e,inter_subset_inter hs (Subset.refl _) he,h'⟩

omit [Fintype V] in
theorem PriceValue.unique {ξ η : ℚ} (h : PriceValue g T l U d H ξ)
    (h' : PriceValue g T l U d H η) : ξ = η := by
  obtain ⟨p,hp⟩ := h.1
  obtain ⟨q,hq⟩ := h'.1
  exact le_antisymm (h'.2 ξ p hp) (h.2 η q hq)

/-- The price LP has an attained optimum on each admissible support. -/
theorem oracle_exists (hne : ∀ C ∈ U, C.Nonempty)
    (hlam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hl : ∀ e, 0 ≤ l e)
    (hd : ∀ A ∈ U, 0 ≤ d A)
    (he : Even T.card) (hspan : Spans g D) (hi : Inside g U l D) :
    ∃ oracle, PriceOracle g T l U d D oracle := by
  obtain ⟨J,hJ,hj⟩ := tree_join hspan he
  have hex (H : Finset E) : ∃ ξ, D ⊆ H → PriceValue g T l U d H ξ := by
    by_cases h : D ⊆ H
    · obtain ⟨K,_,_,hv,_⟩ :=
        restricted_minmax hne hlam ht hl hd (free_super hi h) hj (hJ.trans h)
      exact ⟨_,fun _ => hv⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose oracle hv using hex
  exact ⟨oracle,hv⟩

theorem PriceOracle.correct (ho : PriceOracle g T l U d D oracle)
    (hne : ∀ C ∈ U, C.Nonempty)
    (hlam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hl : ∀ e, 0 ≤ l e)
    (hd : ∀ A ∈ U, 0 ≤ d A)
    (he : Even T.card) (hspan : Spans g D) (hi : Inside g U l D) :
    ValueOracle g T l U d D oracle := by
  obtain ⟨J,hJ,hj⟩ := tree_join hspan he
  intro H h
  obtain ⟨K,hK,hk,hv,hmin⟩ :=
    restricted_minmax hne hlam ht hl hd (free_super hi h) hj (hJ.trans h)
  have heq := hv.unique (ho H h)
  exact ⟨K,hK,hk,heq,fun L hL hL' => heq.ge.trans (hmin L hL hL')⟩

/-- Algorithmic reduction: existence of a suitable protected tree, existence
of the value function specified solely by its price LP, and correctness
of recovery with *any* function satisfying that specification. The trace
has at most |E|+1 entries, all valid LP queries. -/
theorem price_recovery (hconn : Connected g) (he : Even T.card)
    (hne : ∀ C ∈ U, C.Nonempty)
    (hlam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hl : ∀ e, 0 ≤ l e)
    (hd : ∀ A ∈ U, 0 ≤ d A) (hf : Contraction.FreeInterior g U l) :
    ∃ D p, Fundamental g D p ∧ Spans g D ∧ Inside g U l D ∧
      (∃ oracle, PriceOracle g T l U d D oracle) ∧
      ∀ oracle, PriceOracle g T l U d D oracle →
        let r := recover g T D p oracle (univ \ D).toList
        Best g T l U d r.1 ∧
        (∀ K ⊆ r.1, (∀ S, Even (K ∩ g.cut S).card) → K = ∅) ∧
        r.2.length ≤ Fintype.card E + 1 ∧
        (∀ X ∈ r.2, D ⊆ X ∧ Spans g X ∧ Inside g U l X) := by
  obtain ⟨D,p,hp,hspan,hi⟩ := protected_tree hconn hlam hf
  refine ⟨D,p,hp,hspan,hi,oracle_exists hne hlam ht hl hd he hspan hi,?_⟩
  intro oracle ho
  obtain ⟨hb,ha,hcount,hq⟩ := recover_forest hp
    (ho.correct hne hlam ht hl hd he hspan hi) hl hd
  refine ⟨hb,ha,hcount,?_⟩
  intro X hx
  have hs := hq X hx
  exact ⟨hs, fun S hn h => (hspan S hn h).mono (inter_subset_inter hs (Subset.refl _)),
    free_super hi hs⟩

end PCTSP.Recovery
