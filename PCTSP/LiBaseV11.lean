module

public import PCTSP.RuntimeOrderedV10
public import PCTSP.Depots

@[expose] public section

/-! Native-friendly relaxation at a prescribed set I.  This is the
first, rooted contraction stage of the PC-Phi-TSP transfer.  The
contracted terminals are represented by zero-cost edges, without
changing the vertex or edge labels or computing a metric closure. -/
namespace PCTSP.RoutingBase
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (g : Graph V E) (I : Finset V)

structure Partial (W : Finset V) (n : E → ℕ) : Prop where
  required : I ⊆ W
  supp : ∀ e, 0 < n e → g.a e ∈ W ∧ g.b e ∈ W
  connected : ∀ S : Finset V, Disjoint I S → ∀ v ∈ S, v ∈ W →
    0 < ∑ e ∈ g.cut S, n e
  even : ∀ S : Finset V, Disjoint I S → Even (∑ e ∈ g.cut S, n e)

def interior (e : E) : Prop := g.a e ∈ I ∧ g.b e ∈ I
instance (e : E) : Decidable (interior g I e) := inferInstanceAs (Decidable (_ ∧ _))

def auxCost (c : E → ℚ) (e : E) : ℚ := if interior g I e then 0 else c e
def auxPrize (π : V → ℚ) (v : V) : ℚ := if v ∈ I then 0 else π v
def eraseInterior (n : E → ℕ) (e : E) : ℕ := if interior g I e then 0 else n e
def cmpVector (n : E → ℕ) (e : E) : ℚ := n e + if interior g I e then 2 else 0
def rootStar (r : V) : Prop := ∀ v ∈ I, v ≠ r → ∃ e, Adj g e r v

theorem interior_not_cross {e : E} {S : Finset V} (h : Disjoint I S)
    (he : e ∈ g.cut S) : ¬ interior g I e := by
  intro hi
  have ha := disjoint_left.mp h hi.1
  have hb := disjoint_left.mp h hi.2
  simp [Graph.cut,ha,hb] at he

theorem eraseInterior_cut (n : E → ℕ) {S : Finset V} (h : Disjoint I S) :
    (∑ e ∈ g.cut S, eraseInterior g I n e) = ∑ e ∈ g.cut S, n e := by
  apply sum_congr rfl
  intro e he
  simp [eraseInterior,interior_not_cross g I h he]

theorem cmpVector_cut (n : E → ℕ) {S : Finset V} (h : Disjoint I S) :
    mass (cmpVector g I n) (g.cut S) = (∑ e ∈ g.cut S, n e : ℕ) := by
  unfold mass
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro e he
  simp [cmpVector,interior_not_cross g I h he]

/-- Every solution satisfying the weaker root-connectivity and parity
requirements gives a feasible LP point for the zero-terminal-cost instance. -/
theorem cmp_feasible {r : V} (hr : r ∈ I) (hstar : rootStar g I r)
    {W : Finset V} {n : E → ℕ} (h : Partial g I W n) :
    Feasible g r (cmpVector g I n) (ind W) := by
  refine ⟨?_,?_,?_,by simp [ind,h.required hr],?_⟩
  · intro e
    unfold cmpVector
    split <;> positivity
  · intro v
    unfold ind
    split <;> norm_num
  · intro v
    unfold ind
    split <;> norm_num
  · intro S hrs v hvS
    by_cases hv : v ∈ W
    · simp only [ind,hv,if_true,mul_one]
      by_cases hs : Disjoint I S
      · rw [cmpVector_cut g I n hs]
        have hpositive := h.connected S hs v hvS hv
        have heven := h.even S hs
        have htwo : 2 ≤ ∑ e ∈ g.cut S, n e := by
          obtain ⟨k,hk⟩ := heven
          omega
        exact_mod_cast htwo
      · rw [Finset.not_disjoint_iff] at hs
        obtain ⟨u,huI,huS⟩ := hs
        obtain ⟨e,he⟩ := hstar u huI (by aesop)
        have hcross : e ∈ g.cut S := (adj_cross he S).2 (Or.inr ⟨huS,hrs⟩)
        have hi : interior g I e := by
          rcases he with he | he <;> simp [interior,he.1,he.2,hr,huI]
        calc
          (2:ℚ) ≤ cmpVector g I n e := by simp [cmpVector,hi]
          _ ≤ mass (cmpVector g I n) (g.cut S) := by
            exact single_le_sum (f := cmpVector g I n) (fun i _ => by
              unfold cmpVector
              split <;> positivity) hcross
    · simp only [ind,hv,if_false,mul_zero]
      exact sum_nonneg (fun e _ => by unfold cmpVector; split <;> positivity)

theorem cmp_cost_le (c : E → ℚ) (π : V → ℚ) (hc : ∀ e, 0 ≤ c e)
    (W : Finset V) (n : E → ℕ) (hW : I ⊆ W) :
    lp (auxCost g I c) (auxPrize I π) (ind W) (cmpVector g I n) ≤ value c π W n := by
  unfold lp value
  apply add_le_add
  · apply sum_le_sum
    intro e _
    unfold auxCost cmpVector counts
    by_cases he : interior g I e <;> simp [he,mul_nonneg,hc]
  · apply sum_le_sum
    intro v _
    by_cases h : v ∈ W
    · simp [ind,h]
    · have hI : v ∉ I := fun hi => h (hW hi)
      simp [ind,h,auxPrize,hI]

/-- Delete zeroed edges, all of which are internal to I. Every component
still contains a prescribed terminal, and all nonterminal cuts have
even parity. This intentionally does not claim prescribed parity at I. -/
theorem eraseInterior_partial {r : V} (hr : r ∈ I) {W : Finset V} {n : E → ℕ}
    (h : Walk g r r W n) : Partial g I (I ∪ W) (eraseInterior g I n) := by
  refine ⟨subset_union_left,?_,?_,?_⟩
  · intro e he
    have hn : 0 < n e := by
      unfold eraseInterior at he
      split at he <;> omega
    exact ⟨mem_union_right _ (h.support e hn).1,mem_union_right _ (h.support e hn).2⟩
  · intro S hd v hvS hvW
    have hrS : r ∉ S := disjoint_left.mp hd hr
    have hv : v ∈ W := by
      rcases mem_union.mp hvW with hv | hv
      · exact False.elim (disjoint_left.mp hd hv hvS)
      · exact hv
    rw [eraseInterior_cut g I n hd]
    exact h.cross S hrS v hvS hv
  · intro S hd
    rw [eraseInterior_cut g I n hd]
    exact h.tour.even S

theorem eraseInterior_value (c : E → ℚ) (π : V → ℚ) (W : Finset V) (n : E → ℕ) :
    value c π (I ∪ W) (eraseInterior g I n) =
      value (auxCost g I c) (auxPrize I π) W n := by
  unfold value
  congr 1
  · apply sum_congr rfl
    intro e _
    unfold eraseInterior auxCost counts
    by_cases he : interior g I e <;> simp [he]
  · apply sum_congr rfl
    intro v _
    by_cases hI : v ∈ I <;> by_cases hw : v ∈ W <;> simp [auxPrize,hI,hw]

end PCTSP.RoutingBase
