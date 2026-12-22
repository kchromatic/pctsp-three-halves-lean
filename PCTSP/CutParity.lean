module

public import PCTSP.Basic

@[expose] public section

/-!
# Cut parity for labelled joins

A cut count refers to the original graph even when the join is partial.
The projected graph retains all edge labels but drops loops when
forming the two input joins to the exchange.
-/
namespace PCTSP.Contraction
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Number of edges of x crossing S. -/
def n (g : Graph V E) (x : Finset E) (S : Finset V) := (x ∩ g.cut S).card

/-- Cut form of the join condition. -/
def Join (g : Graph V E) (T : Finset V) (x : Finset E) : Prop :=
  ∀ S, n g x S % 2 = (T ∩ S).card % 2

/-- Single-block lifting property. Outside edges (including boundary
edges) are untouched. No restriction is needed on the input inside C. -/
def Lift (g : Graph V E) (U : Finset (Finset V)) (c : E → ℚ) : Prop :=
  ∀ C ∈ U, ∀ x : Finset E, n g x C % 2 = 0 →
    ∃ y : Finset E,
      (∀ e, ¬ (g.a e ∈ C ∧ g.b e ∈ C) → (e ∈ y ↔ e ∈ x)) ∧
      (∀ e ∈ y, g.a e ∈ C → g.b e ∈ C → c e = 0) ∧
      (∀ v ∈ C, n g y {v} % 2 = 0) ∧
      (n g x C ≤ 2 → ∀ A ∈ U, A ⊆ C → n g y A ≤ 2)

/-- Unrestricted multiplicity version of single-block lifting. -/
def GeneralLift (g : Graph V E) (U : Finset (Finset V)) (c : E → ℚ) : Prop :=
  ∀ C ∈ U, ∀ x : Finset E, n g x C % 2 = 0 →
    ∃ y : Finset E,
      (∀ e, ¬ (g.a e ∈ C ∧ g.b e ∈ C) → (e ∈ y ↔ e ∈ x)) ∧
      (∀ e ∈ y, g.a e ∈ C → g.b e ∈ C → c e = 0) ∧
      (∀ v ∈ C, n g y {v} % 2 = 0) ∧
      (∀ A ∈ U, A ⊆ C → n g y A ≤ n g x C)

variable {g : Graph V E} {T A C S : Finset V} {x y : Finset E}
  {U D : Finset (Finset V)} {c : E → ℚ}

omit [DecidableEq E] in
theorem mem_cut {e : E} : e ∈ g.cut S ↔
    (g.a e ∈ S ∧ g.b e ∉ S) ∨ (g.b e ∈ S ∧ g.a e ∉ S) := by
  simp [Graph.cut]

theorem n_insert {v : V} {S : Finset V} (g : Graph V E) (x : Finset E) (hv : v ∉ S) :
    n g x (insert v S) % 2 = (n g x {v} + n g x S) % 2 := by
  induction x using Finset.induction_on with
  | empty => simp [n]
  | @insert e x he ih =>
    have inc (A : Finset V) :
        n g (insert e x) A = n g x A + (if e ∈ g.cut A then 1 else 0) := by
      unfold n
      by_cases h : e ∈ g.cut A
      · have : (insert e x ∩ g.cut A) = insert e (x ∩ g.cut A) := by
          ext f
          by_cases hf : f = e <;> simp [hf,h]
        rw [this, card_insert_of_notMem (by simp [he]), ite_eq_left h]
      · have : (insert e x ∩ g.cut A) = x ∩ g.cut A := by
          ext f
          by_cases hf : f = e <;> simp [hf,h]
        rw [this, ite_eq_right h, add_zero]
    rw [inc,inc,inc]
    by_cases ha : g.a e = v <;> by_cases hb : g.b e = v <;>
      by_cases ha' : g.a e ∈ S <;> by_cases hb' : g.b e ∈ S <;>
        simp [mem_cut,ha,hb,ha',hb',hv] at * <;> omega

theorem of_singletons (h : ∀ v, n g x {v} % 2 = (T ∩ {v}).card % 2) : Join g T x := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp [n,Graph.cut]
  | @insert v S hv ih =>
    rw [n_insert g x hv]
    have hcard : (T ∩ insert v S).card = (T ∩ {v}).card + (T ∩ S).card := by
      have hu : insert v S = {v} ∪ S := by ext; simp
      rw [hu, inter_union_distrib_left, card_union_of_disjoint]
      exact Disjoint.mono inter_subset_right inter_subset_right (disjoint_singleton_left.mpr hv)
    rw [hcard]
    have := h v
    omega

end PCTSP.Contraction
