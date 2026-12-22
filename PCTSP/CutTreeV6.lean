module

public import PCTSP.Protected
public import PCTSP.EJIntegral

@[expose] public section

/-!
The odd-cut separation reduction in v6, §6.2. A cut-tree certificate
supplies a tree, its fundamental cuts, and the min-cut property for its
edge endpoints. Checking the odd fundamental cuts suffices. The construction
of the cut tree itself is separate from this reduction.
-/
namespace PCTSP.CutTreeV6
open Finset Model
variable {V A E : Type} [DecidableEq V] [Fintype V] [DecidableEq A] [Fintype A] [Fintype E]

/-- Edges whose fundamental cuts have an odd terminal count. -/
def oddEdges (D : Finset A) (T : Finset V) (p : A → Finset V) : Finset A :=
  D.filter fun e => (T ∩ p e).card % 2 = 1

variable {tree : Graph V A} {D : Finset A} {T : Finset V} {p : A → Finset V}

omit [Fintype V] in
/-- A tree join is uniquely determined by the fundamental cuts. -/
theorem join_eq_oddEdges {J : Finset A} (hf : Recovery.Fundamental tree D p)
    (hs : J ⊆ D) (hj : Join tree T J) : J = oddEdges D T p := by
  ext e
  by_cases he : e ∈ D
  · have hcut : J ∩ tree.cut (p e) = J ∩ {e} := by
      calc
        J ∩ tree.cut (p e) = J ∩ (D ∩ tree.cut (p e)) := by
          ext f
          constructor
          · rintro h
            exact mem_inter.mpr ⟨(mem_inter.mp h).1,
              mem_inter.mpr ⟨hs (mem_inter.mp h).1,(mem_inter.mp h).2⟩⟩
          · rintro h
            exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp (mem_inter.mp h).2).2⟩
        _ = J ∩ {e} := by rw [hf e he]
    have hpar := hj (p e)
    rw [hcut] at hpar
    rw [oddEdges, mem_filter]
    by_cases h : e ∈ J
    · simp [he,h] 
      rw [inter_eq_right.mpr (singleton_subset_iff.mpr h),card_singleton] at hpar
      omega
    · have h0 : J ∩ {e} = ∅ := by ext f; simp; intro hf' he'; exact h (he' ▸ hf')
      rw [h0,card_empty] at hpar
      simp [he,h]
      omega
  · simp [oddEdges,he,show e ∉ J from fun h => he (hs h)]

/-- An even terminal set admits a join in the cut tree; the edges are
exactly those selected by odd fundamental cuts. -/
theorem oddEdges_join (hf : Recovery.Fundamental tree D p)
    (hs : Recovery.Spans tree D) (ht : Even T.card) : Join tree T (oddEdges D T p) := by
  have hc : EJ.Covers tree T D := by
    intro S h
    apply hs
    · by_contra hn
      simp [oddCut,not_nonempty_iff_eq_empty.mp hn] at h
    · intro he
      subst S
      exact (Nat.not_odd_iff_even.mpr ht) (by simpa [oddCut] using h)
  obtain ⟨J,hsub,hj⟩ := EJ.prune hc
  rw [← join_eq_oddEdges hf hsub hj]
  exact hj

/-- Each tree edge has a fundamental cut that is a minimum cut for its
two endpoints in the input graph. -/
structure Certificate (g : Graph V E) (x : E → ℚ) where
  tree : Graph V A
  edges : Finset A
  shore : A → Finset V
  fundamental : Recovery.Fundamental tree edges shore
  spans : Recovery.Spans tree edges
  mincut : ∀ e ∈ edges, ∀ S : Finset V, e ∈ tree.cut S →
    mass x (g.cut (shore e)) ≤ mass x (g.cut S)
  size : edges.card ≤ Fintype.card V - 1

namespace Certificate
variable {g : Graph V E} {x : E → ℚ} (C : Certificate (A := A) g x)

/-- A finite collection of witnesses for violated odd-cut constraints. -/
def violations (T : Finset V) : Finset A :=
  (oddEdges C.edges T C.shore).filter fun e => mass x (g.cut (C.shore e)) < 1

theorem violated_shores (he : e ∈ C.violations T) :
    oddCut T (C.shore e) ∧ mass x (g.cut (C.shore e)) < 1 := by
  obtain ⟨h,hcap⟩ := mem_filter.mp he
  exact ⟨Nat.odd_iff.mpr (mem_filter.mp h).2,hcap⟩

/-- Every deficient odd cut crosses a tree edge with an odd fundamental
cut of no greater capacity. -/
theorem witness (ht : Even T.card) {S : Finset V} (hodd : oddCut T S)
    (hbad : mass x (g.cut S) < 1) :
    ∃ e ∈ C.violations T, mass x (g.cut (C.shore e)) ≤ mass x (g.cut S) := by
  let J := oddEdges C.edges T C.shore
  have hj : Join C.tree T J := oddEdges_join C.fundamental C.spans ht
  have hp := hj S
  rw [oddCut,Nat.odd_iff] at hodd
  have hn : (J ∩ C.tree.cut S).Nonempty := by
    apply card_pos.mp
    omega
  obtain ⟨e,he⟩ := hn
  obtain ⟨heJ,hecut⟩ := mem_inter.mp he
  have heD : e ∈ C.edges := (mem_filter.mp heJ).1
  have hmin := C.mincut e heD S hecut
  exact ⟨e,mem_filter.mpr ⟨heJ,hmin.trans_lt hbad⟩,hmin⟩

/-- Exact separation: an empty list of violating tree edges certifies
all odd-cut inequalities, given the cut-tree certificate. -/
theorem no_violations_iff (ht : Even T.card) :
    C.violations T = ∅ ↔ ∀ S, oddCut T S → 1 ≤ mass x (g.cut S) := by
  constructor
  · intro hn S hodd
    by_contra hl
    obtain ⟨e,he,_⟩ := C.witness ht hodd (lt_of_not_ge hl)
    rw [hn] at he
    exact (notMem_empty e he).elim
  · intro h
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨hodd,hcap⟩ := C.violated_shores he
    exact not_lt_of_ge (h _ hodd) hcap

/-- The scan considers at most one candidate per tree edge, and at most
one fewer candidate than the number of vertices. -/
theorem test_count (T : Finset V) :
    (oddEdges C.edges T C.shore).card ≤ Fintype.card V - 1 :=
  (card_filter_le _ _).trans C.size

theorem violation_count (T : Finset V) : (C.violations T).card ≤ Fintype.card V - 1 :=
  (card_filter_le _ _).trans (C.test_count T)

end Certificate
end PCTSP.CutTreeV6
