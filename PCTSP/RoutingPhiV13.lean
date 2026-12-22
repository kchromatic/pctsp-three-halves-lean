module

public import PCTSP.RoutingPatternV13

@[expose] public section

/-! Φ-TSP from prescribed pairs. The default is a feasible star. The
algorithm tests only patterns of bounded length and takes a cheapest
realization returned by the pair solver. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}
variable {ps qs rs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}
variable {π : V → ℚ} {ρ δ : ℚ}
variable {j u m : V × V → ℕ} {a b x y : V} {e : V × V} {A X : Finset V}
variable {I B : Finset V} {h k : ℕ} {β : ℚ} {cities : List V}
open Routing
variable {T H : Finset V} {P : Finset (Finset V)}

theorem star_phi (hs : s ∈ I) (ht : T ⊆ I) (he : Even T.card)
    (hP : ∀ D ∈ P, D ⊆ I) : Phi I T P I (star s I T) := by
  refine ⟨Subset.rfl,fun _ => star_support hs ht,?_,fun _ _ h => h,?_⟩
  · have aux (A : Finset V) (ha : s ∉ A) : crossCount A (star s I T) % 2 = (T ∩ A).card % 2 := by
      rw [star,cross_add,cross_add,spokes_cross ha,spokes_cross ha]
      omega
    intro A
    by_cases ha : s ∈ A
    · have hp := aux Aᶜ (by simpa)
      rw [crossCount,cut_compl] at hp
      rw [crossCount,hp]
      have h := card_filter_add_card_filter_not (s := T) (fun x => x ∈ A)
      have hh : T.filter (fun x => x ∉ A) = T ∩ Aᶜ := by ext; simp
      rw [hh,filter_mem_eq_inter] at h
      rw [Nat.even_iff] at he
      omega
    · exact aux A ha
  · intro A ha D hD x hx y hy
    have hh (v : V) (hv : v ∈ I) : s ∈ A ↔ v ∈ A := by
      exact ha (s,v) (by simp [star,spokes_eval,hv])
    exact (hh _ (hP _ hD hx)).symm.trans (hh _ (hP _ hD hy))

def patterns (cities : List V) (k : ℕ) (I T : Finset V) (P : Finset (Finset V)) :=
  (words (cities.product cities) (widthPhi k)).filter fun ps => decide (Pattern I T P ps)

abbrev Choice (V : Type) := Finset V × (V × V → ℕ)

def objective (d : V → V → ℚ) (π : V → ℚ) (c : Choice V) :=
  value (pairCost d) π c.1 c.2

def prefer (d : V → V → ℚ) (π : V → ℚ) (a b : Choice V) :=
  if objective d π a ≤ objective d π b then a else b

def usePairs (F : Family V) (k : ℕ) (π : V → ℚ) (ps : List (V × V)) : Choice V :=
  let ans := F (widthPhi k) π ps
  (ans.sites,ans.used)

def solvePhi (cities : List V) (d : V → V → ℚ) (F : Family V) (k : ℕ) (π : V → ℚ)
    (I T : Finset V) (P : Finset (Finset V)) (s : V) : Choice V :=
  ((patterns cities k I T P).map (usePairs F k π)).foldr (prefer d π) (I,star s I T)

theorem prefer_ok (xs : List (Choice V)) (a : Choice V) (ha : Phi I T P a.1 a.2)
    (h : ∀ c ∈ xs, Phi I T P c.1 c.2) :
    let b := xs.foldr (prefer d π) a
    Phi I T P b.1 b.2 ∧ ∀ c ∈ xs, objective d π b ≤ objective d π c := by
  induction xs with
  | nil => simp [ha]
  | cons x xs ih =>
    obtain ⟨hb,hl⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have hx := h x (by simp)
    simp only [List.foldr_cons,prefer]
    split
    next he =>
      refine ⟨hx,fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl|hc
      · exact le_rfl
      exact he.trans (hl _ hc)
    next he =>
      refine ⟨hb,fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl|hc
      · exact (le_of_not_ge he)
      exact hl _ hc

theorem phi_bound {F : Family V} (hall : ∀ x, x ∈ cities)
    (hF : Good d β F) (hn : ∀ x, 0 ≤ π x) (hk : I.card ≤ k)
    (hs : s ∈ I) (ht : T ⊆ I) (he : Even T.card) (hP : ∀ D ∈ P, D ⊆ I) :
    let a := solvePhi cities d F k π I T P s
    Phi I T P a.1 a.2 ∧ ∀ W n, Phi I T P W n →
      objective d π a ≤ β * value (pairCost d) π W n := by
  let xs := (patterns cities k I T P).map (usePairs F k π)
  have h (c : Choice V) (hc : c ∈ xs) : Phi I T P c.1 c.2 := by
    obtain ⟨ps,hps,rfl⟩ := List.mem_map.mp hc
    exact pattern_sound (of_decide_eq_true (List.mem_filter.mp hps).2)
      ht hP (F (widthPhi k) π ps).ok
  obtain ⟨ha,hb⟩ := prefer_ok (d := d) (π := π) xs (I,star s I T) (star_phi hs ht he hP) h
  refine ⟨ha,fun W n p => ?_⟩
  obtain ⟨ps,q,hl,hi,hL⟩ := p.refinement ⟨s,hs⟩ ht hk
  have hp : ps ∈ patterns cities k I T P := List.mem_filter.mpr
    ⟨mem_words (by simp [hall]) hl,decide_eq_true (pattern_complete p hP q hi hL)⟩
  exact (hb _ (List.mem_map_of_mem hp)).trans (hF _ π hn q hl)

end PCTSP.RoutingReduction
