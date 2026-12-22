module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Uniform.Frontier.Interface
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The labelled multigraph, integer cut objective and reduction from
T-cuts to pairs, from WTAP.Separation and Time.TCut.
-/
noncomputable section
namespace WTAP.Local.Separation

open Finset
open scoped Classical

variable {V K : Type}

/-- An undirected multigraph with an even set of terminals. Empty columns
become loops. The labels of parallel edges are retained. -/
structure Graph (V K : Type) where
  ends : K → Bool → V
  terminals : Finset V
  even : Even terminals.card

namespace Graph

variable [DecidableEq V] (G : Graph V K)

def tCut (U : Finset V) : Prop := Odd (G.terminals ∩ U).card

def crosses (U : Finset V) (k : K) : Prop :=
  ¬ (G.ends k false ∈ U ↔ G.ends k true ∈ U)

variable [Fintype K]

def capacity (w : K → ℝ) (U : Finset V) : ℝ :=
  ∑ k, if G.crosses U k then w k else 0

/-- Specification of a minimum T-cut oracle on an undirected multigraph.
The caller supplies nonnegative capacities and a nonempty family of T-cuts. -/
def Minimum (w : K → ℝ) (U : Finset V) : Prop :=
  G.tCut U ∧ ∀ W, G.tCut W → G.capacity w U ≤ G.capacity w W

end Graph

/-- The oracle can use ordinary integer arithmetic throughout. -/
def Graph.intCapacity [DecidableEq V] [Fintype K] (G : Graph V K)
    (w : K → ℕ) (U : Finset V) : ℕ :=
  ∑ k, if G.crosses U k then w k else 0

def Graph.IntMinimum [DecidableEq V] [Fintype K] (G : Graph V K)
    (w : K → ℕ) (U : Finset V) : Prop :=
  G.tCut U ∧ ∀ W, G.tCut W → G.intCapacity w U ≤ G.intCapacity w W

theorem Graph.intCapacity_cast [DecidableEq V] [Fintype K] (G : Graph V K)
    (w : K → ℕ) (U : Finset V) :
    (G.intCapacity w U : ℝ) = G.capacity (fun k => w k) U := by
  simp [Graph.intCapacity, Graph.capacity]

end WTAP.Local.Separation
end


/-!
# Minimum T-cut by ordinary pair cuts on one fixed graph

At a nonempty even terminal set T pick distinct s,t and ask once for a
minimum s-t cut A.  If A is odd, delete s and t and retain a strictly
cheaper residual answer if one exists.  It cannot separate s and t.
If A is even, recurse on T ∩ A and T ∩ Aᶜ separately.  Orient each answer
away from the terminal on the other shore and intersect with its own shore.
Submodularity ensures that this projection does not increase its cost.

No contraction, change of capacities or change of vertex labels occurs.
The evaluator counts all ordinary minimum-cut calls, including both
children in the even case.  This file treats the ordinary s-t solver as
an explicit parameter.
-/

namespace WTAP.Time.TCut
open Finset
variable {V : Type} [LinearOrder V] [Fintype V]

/-- Hypotheses on the cut function. -/
structure SymmetricSubmodular (f : Finset V → ℕ) : Prop where
  symm : ∀ X, f Xᶜ = f X
  submod : ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y

/-- The selected shore contains the first endpoint. -/
def PairMin (f : Finset V → ℕ) (s t : V) (A : Finset V) : Prop :=
  s ∈ A ∧ t ∉ A ∧ ∀ X, s ∈ X → t ∉ X → f A ≤ f X

def Correct (f : Finset V → ℕ) (ask : V → V → Finset V) : Prop :=
  ∀ s t, s ≠ t → PairMin f s t (ask s t)

def odd (T X : Finset V) := Odd (T ∩ X).card

def Best (f : Finset V → ℕ) (T X : Finset V) : Prop :=
  odd T X ∧ ∀ Y, odd T Y → f X ≤ f Y

variable {f : Finset V → ℕ} {T A X : Finset V} {s t : V}

theorem PairMin.reverse (h : PairMin f s t A) (hf : SymmetricSubmodular f) :
    PairMin f t s Aᶜ := by
  refine ⟨mem_compl.mpr h.2.1,by simpa using h.1,fun Y ht hs => ?_⟩
  rw [hf.symm]
  have h' := h.2.2 Yᶜ (mem_compl.mpr hs) (by simpa using ht)
  rwa [hf.symm] at h'

theorem PairMin.cheaper (h : PairMin f s t A) (hf : SymmetricSubmodular f)
    (hx : f X < f A) : s ∈ X ↔ t ∈ X := by
  constructor
  · intro hs
    by_contra ht
    exact (h.2.2 X hs ht).not_gt hx
  · intro ht
    by_contra hs
    have hh := (h.reverse hf).2.2 X ht hs
    rw [hf.symm] at hh
    exact hh.not_gt hx

theorem partition (T A : Finset V) :
    (T ∩ A).card + (T ∩ Aᶜ).card = T.card := by
  have hh : T ∩ Aᶜ = T \ A := by ext; simp
  rw [hh]
  exact card_inter_add_card_sdiff T A

theorem split_odd (A : Finset V) (hx : odd T X) :
    odd (T ∩ A) X ∨ odd (T ∩ Aᶜ) X := by
  have h := partition (T ∩ X) A
  rw [inter_right_comm T X A, inter_right_comm T X Aᶜ] at h
  simp only [odd,Nat.odd_iff] at hx ⊢
  omega

theorem odd_compl (he : Even T.card) (hx : odd T X) : odd T Xᶜ := by
  have h := partition T X
  simp only [odd,Nat.odd_iff,Nat.even_iff] at he hx ⊢
  omega

/-- Project to the shore A after orienting away from t. -/
def project (A : Finset V) (t : V) (X : Finset V) : Finset V :=
  A ∩ (if t ∈ X then Xᶜ else X)

theorem PairMin.project_spec (h : PairMin f s t A) (hf : SymmetricSubmodular f)
    (he : Even (T ∩ A).card) (hx : odd (T ∩ A) X) :
    odd T (project A t X) ∧ f (project A t X) ≤ f X := by
  let W := if t ∈ X then Xᶜ else X
  have ho : odd (T ∩ A) W := by
    unfold W
    split
    · exact odd_compl he hx
    · exact hx
  have ht : t ∉ W := by by_cases ht : t ∈ X <;> simp [W,ht]
  have hw : f W = f X := by unfold W; split <;> simp [hf.symm]
  refine ⟨?_,?_⟩
  · change Odd (T ∩ (A ∩ W)).card
    rw [← inter_assoc]
    exact ho
  · have h₁ := hf.submod A W
    have h₂ := h.2.2 (A ∪ W) (mem_union_left _ h.1)
      (by simp [h.2.1,ht])
    change f (A ∩ W) ≤ f X
    omega

omit [Fintype V] in
theorem delete_size (hs : s ∈ T) (ht : t ∈ T) (hne : s ≠ t) :
    ((T.erase s).erase t).card + 2 = T.card := by
  have h₁ := card_erase_add_one hs
  have h₂ := card_erase_add_one (mem_erase.mpr ⟨hne.symm,ht⟩)
  omega

omit [Fintype V] in
theorem delete_odd (hs : s ∈ T) (ht : t ∈ T) (hne : s ≠ t)
    (hh : s ∈ X ↔ t ∈ X) :
    odd ((T.erase s).erase t) X ↔ odd T X := by
  have h₀ : (T.erase s).erase t ∩ X = ((T ∩ X).erase s).erase t := by
    ext x
    simp only [mem_inter,mem_erase]
    tauto
  unfold odd
  rw [h₀]
  by_cases hx : s ∈ X
  · have h₁ := delete_size (mem_inter.mpr ⟨hs,hx⟩)
      (mem_inter.mpr ⟨ht,hh.mp hx⟩) hne
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  · have h₁ : s ∉ T ∩ X := by simp [hx]
    have h₂ : t ∉ T ∩ X := by simp [← hh,hx]
    rw [erase_eq_of_notMem h₁,erase_eq_of_notMem h₂]


/-- The second field is the number of pair queries in the computation. -/
structure Result (V : Type) where
  shore : Finset V
  calls : ℕ

/-- An empty residual terminal set is handled separately, since it has
no odd cuts. The test for strict improvement is essential here. -/
def oddStep (f : Finset V → ℕ) (A D : Finset V) (R : Result V) : Result V :=
  ⟨if D.Nonempty ∧ f R.shore < f A then R.shore else A, R.calls + 1⟩

def evenStep (f : Finset V → ℕ) (A : Finset V) (s t : V) (R Q : Result V) : Result V :=
  let X := project A t R.shore
  let Y := project Aᶜ s Q.shore
  ⟨if f X ≤ f Y then X else Y, R.calls + Q.calls + 1⟩

/-- Fixed choices of s,t via the input ordering of vertices. The depth
guard only handles malformed input and is never needed on a nonempty
even terminal set when the initial fuel is its cardinality. -/
def go (f : Finset V → ℕ) (ask : V → V → Finset V) : ℕ → Finset V → Result V
  | 0, _ => ⟨∅,0⟩
  | k+1, T =>
    if h : T.Nonempty then
      let s := T.min' h
      if h' : (T.erase s).Nonempty then
        let t := (T.erase s).min' h'
        let A := ask s t
        if (T ∩ A).card % 2 = 1 then
          let D := (T.erase s).erase t
          oddStep f A D (go f ask k D)
        else
          evenStep f A s t (go f ask k (T ∩ A)) (go f ask k (T ∩ Aᶜ))
      else ⟨∅,0⟩
    else ⟨∅,0⟩

def Spec (f : Finset V → ℕ) (T : Finset V) (R : Result V) : Prop :=
  (T.Nonempty → Best f T R.shore) ∧ R.calls ≤ T.card - 1

theorem oddStep_spec (hf : SymmetricSubmodular f)
    (hs : s ∈ T) (ht : t ∈ T) (hne : s ≠ t)
    (hm : PairMin f s t A) (ho : odd T A)
    {R : Result V} (hr : Spec f ((T.erase s).erase t) R) :
    Spec f T (oddStep f A ((T.erase s).erase t) R) := by
  let D := (T.erase s).erase t
  have hd := delete_size hs ht hne
  refine ⟨fun _ => ?_,?_⟩
  · have improve (Y : Finset V) (hy : odd T Y) (hlt : f Y < f A) :
        D.Nonempty ∧ f R.shore ≤ f Y := by
      have hy' : odd D Y := (delete_odd hs ht hne (hm.cheaper hf hlt)).mpr hy
      have hn : D.Nonempty := by
        by_contra he
        have h₀ : D = ∅ := not_nonempty_iff_eq_empty.mp he
        simp [odd,h₀] at hy'
      exact ⟨hn,(hr.1 hn).2 Y hy'⟩
    change Best f T (if D.Nonempty ∧ f R.shore < f A then R.shore else A)
    split
    · rename_i h
      have h₁ := (hr.1 h.1).1
      refine ⟨(delete_odd hs ht hne (hm.cheaper hf h.2)).mp h₁,fun Y hy => ?_⟩
      rcases lt_or_ge (f Y) (f A) with hl|hl
      · exact (improve Y hy hl).2
      · exact h.2.le.trans hl
    · rename_i h
      refine ⟨ho,fun Y hy => le_of_not_gt (fun hl => ?_)⟩
      obtain ⟨hd',hr'⟩ := improve Y hy hl
      exact h ⟨hd',lt_of_le_of_lt hr' hl⟩
  · change R.calls + 1 ≤ _
    have := hr.2
    omega

theorem evenStep_spec (hf : SymmetricSubmodular f)
    (hs : s ∈ T) (ht : t ∈ T) (hm : PairMin f s t A)
    (hl : Even (T ∩ A).card) (hr : Even (T ∩ Aᶜ).card)
    {R Q : Result V} (hR : Spec f (T ∩ A) R) (hQ : Spec f (T ∩ Aᶜ) Q) :
    Spec f T (evenStep f A s t R Q) := by
  have hL : (T ∩ A).Nonempty := ⟨s,mem_inter.mpr ⟨hs,hm.1⟩⟩
  have hH : (T ∩ Aᶜ).Nonempty := ⟨t,mem_inter.mpr ⟨ht,mem_compl.mpr hm.2.1⟩⟩
  have h₁ := hR.1 hL
  have h₂ := hQ.1 hH
  obtain ⟨ho,hc⟩ := hm.project_spec hf hl h₁.1
  obtain ⟨ho',hc'⟩ := (hm.reverse hf).project_spec hf hr h₂.1
  constructor
  · intro _
    let X := project A t R.shore
    let Y := project Aᶜ s Q.shore
    have low (W : Finset V) (hw : odd T W) : min (f X) (f Y) ≤ f W := by
      rcases split_odd A hw with hw|hw
      · exact (min_le_left _ _).trans (hc.trans (h₁.2 W hw))
      · exact (min_le_right _ _).trans (hc'.trans (h₂.2 W hw))
    change Best f T (if f X ≤ f Y then X else Y)
    split
    · rename_i h
      exact ⟨ho,fun W hw => (min_eq_left h).symm.le.trans (low W hw)⟩
    · rename_i h
      exact ⟨ho',fun W hw => (min_eq_right (le_of_not_ge h)).symm.le.trans (low W hw)⟩
  · change R.calls + Q.calls + 1 ≤ _
    have := hR.2
    have hq := hQ.2
    have hl' := card_pos.mpr hL
    have hr' := card_pos.mpr hH
    have hp := partition T A
    omega


theorem go_spec {ask : V → V → Finset V}
    (hf : SymmetricSubmodular f) (hask : Correct f ask)
    (k : ℕ) (he : Even T.card) (hk : T.card ≤ k) :
    Spec f T (go f ask k T) := by
  induction k generalizing T with
  | zero =>
    have h₀ : T = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    simp [h₀,go,Spec]
  | succ k ih =>
    rw [go]
    by_cases h : T.Nonempty
    · rw [dite_eq_left h]
      let s := T.min' h
      have hs : s ∈ T := min'_mem T h
      have hi := card_erase_add_one hs
      have hp := card_pos.mpr h
      rw [Nat.even_iff] at he
      have h' : (T.erase s).Nonempty := card_pos.mp (by omega)
      dsimp only
      rw [dite_eq_left h']
      let t := (T.erase s).min' h'
      have ht : t ∈ T.erase s := min'_mem _ _
      obtain ⟨hne,ht'⟩ := mem_erase.mp ht
      let A := ask s t
      have hm : PairMin f s t A := hask s t hne.symm
      by_cases ho : (T ∩ A).card % 2 = 1
      · rw [ite_eq_left ho]
        have hd := delete_size hs ht' hne.symm
        exact oddStep_spec hf hs ht' hne.symm hm (Nat.odd_iff.mpr ho)
          (ih (Nat.even_iff.mpr (by omega)) (by omega))
      · rw [ite_eq_right ho]
        have hl : 0 < (T ∩ A).card := card_pos.mpr ⟨s,mem_inter.mpr ⟨hs,hm.1⟩⟩
        have hr : 0 < (T ∩ Aᶜ).card :=
          card_pos.mpr ⟨t,mem_inter.mpr ⟨ht',mem_compl.mpr hm.2.1⟩⟩
        have hh := partition T A
        have he₁ : Even (T ∩ A).card := Nat.even_iff.mpr (by omega)
        have he₂ : Even (T ∩ Aᶜ).card := Nat.even_iff.mpr (by omega)
        exact evenStep_spec hf hs ht' hm he₁ he₂
          (ih he₁ (by omega)) (ih he₂ (by omega))
    · rw [dite_eq_right h]
      simp [Spec,h]

section Graph
open WTAP.Local.Separation

variable {K : Type} [Fintype K]

def edge (a b : V) (w : ℕ) (X : Finset V) := if (a ∈ X ↔ b ∈ X) then 0 else w

theorem edge_symm (a b : V) (w : ℕ) : SymmetricSubmodular (edge a b w) := by
  constructor
  · intro X
    simp [edge,not_iff_not]
  · intro X Y
    by_cases h₁ : a ∈ X <;> by_cases h₂ : b ∈ X <;>
      by_cases h₃ : a ∈ Y <;> by_cases h₄ : b ∈ Y <;>
      simp [edge,h₁,h₂,h₃,h₄]

/-- Executable cut evaluation using only comparisons and natural sums. -/
def value (G : Graph V K) (w : K → ℕ) (X : Finset V) : ℕ :=
  ∑ k, edge (G.ends k false) (G.ends k true) (w k) X

omit [Fintype V] in
theorem value_eq (G : Graph V K) (w : K → ℕ) : value G w = G.intCapacity w := by
  funext X
  unfold value Graph.intCapacity
  refine sum_congr rfl fun k _ => ?_
  unfold edge Graph.crosses
  split <;> simp [*]

theorem value_submod (G : Graph V K) (w : K → ℕ) : SymmetricSubmodular (value G w) := by
  constructor
  · exact fun X => sum_congr rfl (fun k _ => (edge_symm _ _ _).symm X)
  · intro X Y
    unfold value
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun k _ => (edge_symm _ _ _).submod X Y

/-- Pair solver for one graph. The algorithm queries only this graph. -/
def solve (G : Graph V K) (w : K → ℕ) (ask : V → V → Finset V) : Result V :=
  go (value G w) ask G.terminals.card G.terminals

theorem solve_spec (G : Graph V K) (w : K → ℕ) (ask : V → V → Finset V)
    (hask : Correct (G.intCapacity w) ask) (hn : ∃ U, G.tCut U) :
    G.IntMinimum w (solve G w ask).shore ∧
    (solve G w ask).calls ≤ G.terminals.card - 1 := by
  have ht : G.terminals.Nonempty := by
    obtain ⟨U,hu⟩ := hn
    by_contra h
    simp [Graph.tCut,not_nonempty_iff_eq_empty.mp h] at hu
  rw [← value_eq] at hask
  have hh := go_spec (value_submod G w) hask _ G.even le_rfl
  refine ⟨?_,hh.2⟩
  have h := hh.1 ht
  change Best (G.intCapacity w) G.terminals (solve G w ask).shore
  rw [← value_eq]
  exact h

end Graph


#print axioms solve_spec
end WTAP.Time.TCut
