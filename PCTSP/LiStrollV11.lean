module

public import PCTSP.LiBaseV11

@[expose] public section

/-! A fully explicit two-terminal repair of the Li contraction stage.
Only one original s--t edge can ever be necessary. -/
namespace PCTSP.RoutingBase
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (g : Graph V E) (s t : V)

def terminalPair : Finset V := {s,t}
def pairEdges : Finset E := (g.cut {s}).filter (interior g (terminalPair s t))
def erasedParity (n : E → ℕ) : ℕ := ∑ e ∈ pairEdges g s t, n e
def repaired (e₀ : E) (n : E → ℕ) : E → ℕ :=
  eraseInterior g (terminalPair s t) n +
    (if Even (erasedParity g s t n) then unitEdge e₀ else 0)

theorem interior_cut_pair (S : Finset V) (hs : s ∈ S ↔ t ∈ S) :
    (g.cut S).filter (interior g (terminalPair s t)) = ∅ := by
  ext e
  simp only [mem_filter,notMem_empty,iff_false]
  intro ⟨hc,hi⟩
  simp [interior,terminalPair] at hi
  simp [Graph.cut] at hc
  rcases hi with ⟨ha|ha,hb|hb⟩ <;> simp_all

theorem interior_cut_pair_cross (S : Finset V) (hs : ¬ (s ∈ S ↔ t ∈ S)) :
    (g.cut S).filter (interior g (terminalPair s t)) = pairEdges g s t := by
  ext e
  simp only [pairEdges,mem_filter]
  constructor <;> intro ⟨he,hi⟩ <;> refine ⟨?_,hi⟩
  · have hst : s ≠ t := fun h => hs (by rw [h])
    simp [interior,terminalPair] at hi
    simp [Graph.cut] at he ⊢
    rcases hi with ⟨ha|ha,hb|hb⟩ <;> simp_all [Ne.symm hst]
  · simp [interior,terminalPair] at hi
    simp [Graph.cut] at he ⊢
    rcases hi with ⟨ha|ha,hb|hb⟩ <;> simp_all <;> tauto

theorem cut_split (n : E → ℕ) (S : Finset V) :
    ∑ e ∈ g.cut S, n e =
      (∑ e ∈ g.cut S, eraseInterior g (terminalPair s t) n e) +
        ∑ e ∈ (g.cut S).filter (interior g (terminalPair s t)), n e := by
  rw [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  unfold eraseInterior
  split <;> simp_all

theorem repaired_boundary {Z : Finset V} {n : E → ℕ} (h : Walk g s s Z n)
    {e₀ : E} (he : Adj g e₀ s t) :
    ∀ S : Finset V, Odd (∑ e ∈ g.cut S, repaired g s t e₀ n e) ↔
      (s ∈ S ∧ t ∉ S) ∨ (t ∈ S ∧ s ∉ S) := by
  intro S
  have hn := h.tour.even S
  have hsplit := cut_split g s t n S
  have hcross := adj_cross he S
  unfold repaired
  by_cases hp : Even (erasedParity g s t n)
  · rw [if_pos hp]
    simp only [Pi.add_apply,sum_add_distrib,unit_sum]
    by_cases hst : s ∈ S ↔ t ∈ S
    · rw [interior_cut_pair g s t S hst,sum_empty,add_zero] at hsplit
      have hnc : ¬ ((s ∈ S ∧ t ∉ S) ∨ (t ∈ S ∧ s ∉ S)) := by tauto
      rw [if_neg (mt hcross.mp hnc),add_zero]
      rw [← hsplit]
      exact iff_of_false (Nat.not_odd_iff_even.mpr hn) hnc
    · rw [interior_cut_pair_cross g s t S hst] at hsplit
      change ∑ e ∈ g.cut S, n e = _ + erasedParity g s t n at hsplit
      have hs : (s ∈ S ∧ t ∉ S) ∨ (t ∈ S ∧ s ∉ S) := by tauto
      rw [if_pos (hcross.mpr hs),iff_true_intro hs]
      have hh := hsplit ▸ hn
      simp only [Nat.even_add, iff_true_intro hp, iff_true] at hh
      have hnodd : Odd ((∑ e ∈ g.cut S, eraseInterior g (terminalPair s t) n e) + 1) := by
        rw [Nat.odd_add]
        simp [hh]
      exact iff_true_intro hnodd
  · rw [if_neg hp,add_zero]
    by_cases hst : s ∈ S ↔ t ∈ S
    · rw [interior_cut_pair g s t S hst,sum_empty,add_zero] at hsplit
      have hnc : ¬ ((s ∈ S ∧ t ∉ S) ∨ (t ∈ S ∧ s ∉ S)) := by tauto
      rw [← hsplit]
      exact iff_of_false (Nat.not_odd_iff_even.mpr hn) hnc
    · rw [interior_cut_pair_cross g s t S hst] at hsplit
      change ∑ e ∈ g.cut S, n e = _ + erasedParity g s t n at hsplit
      have hs : (s ∈ S ∧ t ∉ S) ∨ (t ∈ S ∧ s ∉ S) := by tauto
      rw [iff_true_intro hs]
      have hh := hsplit ▸ hn
      rw [Nat.even_add, iff_false_intro hp, iff_false] at hh
      exact iff_true_intro (Nat.not_even_iff_odd.mp hh)

/-- After erasing the free s--t edges, add one paid s--t edge iff the
erased crossing count was even. This restores both parity and connectivity. -/
theorem repaired_stroll {Z : Finset V} {n : E → ℕ} (h : Walk g s s Z n)
    {e₀ : E} (he : Adj g e₀ s t) :
    Routing.Stroll g s t (terminalPair s t ∪ Z) (repaired g s t e₀ n) := by
  let I := terminalPair s t
  have hp := eraseInterior_partial g I (by simp [I,terminalPair]) h
  have hb := repaired_boundary g s t h he
  refine ⟨by simp [I,terminalPair],by simp [I,terminalPair],?_,?_,hb⟩
  · intro e hpos
    unfold repaired at hpos
    by_cases hh : 0 < eraseInterior g (terminalPair s t) n e
    · exact hp.supp e hh
    · have hzero : eraseInterior g (terminalPair s t) n e = 0 := by omega
      simp only [Pi.add_apply,hzero,zero_add] at hpos
      by_cases hh' : Even (erasedParity g s t n)
      · rw [if_pos hh'] at hpos
        unfold unitEdge at hpos
        have hE : e = e₀ := by split at hpos <;> omega
        subst e
        rcases he with he|he <;> simp [he.1,he.2,terminalPair]
      · simp [hh'] at hpos
  · intro S hs v hv hV
    by_cases ht : t ∈ S
    · have ho := (hb S).mpr (Or.inr ⟨ht,hs⟩)
      rw [Nat.odd_iff] at ho
      omega
    · have hd : Disjoint (terminalPair s t) S := by
        simp [terminalPair,hs,ht]
      have hp' := hp.connected S hd v hv hV
      apply lt_of_lt_of_le hp'
      apply sum_le_sum
      intro e _
      unfold repaired
      dsimp [I]
      exact Nat.le_add_right _ _

theorem repaired_cost {e₀ : E} {W : Finset V} {n : E → ℕ}
    (c : E → ℚ) (π : V → ℚ) (hc : 0 ≤ c e₀) :
    value c π (terminalPair s t ∪ W) (repaired g s t e₀ n) ≤
      value (auxCost g (terminalPair s t) c) (auxPrize (terminalPair s t) π) W n + c e₀ := by
  rw [← eraseInterior_value g (terminalPair s t)]
  unfold value repaired
  by_cases hp : Even (erasedParity g s t n)
  · rw [if_pos hp]
    simp [cost,counts,Pi.add_apply,Nat.cast_add,mul_add,sum_add_distrib,unitEdge]
    ring_nf
    rfl
  · rw [if_neg hp,add_zero]
    linarith

theorem stroll_partial {W : Finset V} {n : E → ℕ} (h : Walk g s t W n) :
    Partial g (terminalPair s t) W n := by
  refine ⟨?_,h.support,?_,?_⟩
  · intro z hz
    simp [terminalPair] at hz
    exact hz.elim (fun hz => hz ▸ h.start) (fun hz => hz ▸ h.finish)
  · intro S hd v hv hvW
    exact h.cross S (disjoint_left.mp hd (by simp [terminalPair])) v hv hvW
  · intro S hd
    have hs : s ∉ S := disjoint_left.mp hd (by simp [terminalPair])
    have ht : t ∉ S := disjoint_left.mp hd (by simp [terminalPair])
    exact Nat.not_odd_iff_even.mp (by simpa [hs,ht] using not_congr (h.parity S))

#print axioms repaired_stroll
#print axioms repaired_cost
end PCTSP.RoutingBase
