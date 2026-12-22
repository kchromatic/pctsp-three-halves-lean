module

public import PCTSP.RoutingSavingsV13
public import PCTSP.Depots

@[expose] public section

/-! A prize-collecting Φ instance, stated by cuts. A doubled star at a
terminal connects all components. A second star corrects the odd degrees.
The auxiliary copies are subsequently removed, including any loop at the root. -/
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
variable {T : Finset V} {P : Finset (Finset V)}

abbrev Shut (n : V × V → ℕ) (A : Finset V) := Closed (pairs V) n A

def SameSide (A D : Finset V) := ∀ x ∈ D, ∀ y ∈ D, x ∈ A ↔ y ∈ A

structure Phi (I T : Finset V) (P : Finset (Finset V))
    (W : Finset V) (n : V × V → ℕ) : Prop where
  roots : I ⊆ W
  support : ∀ e, 0 < n e → e.1 ∈ W ∧ e.2 ∈ W
  parity : ∀ A, crossCount A n % 2 = (T ∩ A).card % 2
  anchored : ∀ A, Shut n A → Disjoint A I → Disjoint A W
  groups : ∀ A, Shut n A → ∀ D ∈ P, SameSide A D

theorem Phi.odd (p : Phi I T P W n) (x : V) :
    Odd (crossCount {x} n) ↔ x ∈ T := by
  rw [Nat.odd_iff,p.parity]
  by_cases hx : x ∈ T <;> simp [hx]

def spokes (s : V) (A : Finset V) : V × V → ℕ := fun e => ∑ x ∈ A, unitEdge (s,x) e
def star (s : V) (I T : Finset V) := spokes s I + spokes s I + spokes s T

theorem spokes_eval (s : V) (A : Finset V) (x y : V) :
    spokes s A (x,y) = if x = s ∧ y ∈ A then 1 else 0 := by
  by_cases hx : x = s <;> simp [spokes,unitEdge,hx]

theorem star_support (hs : s ∈ I) (ht : T ⊆ I) (he : 0 < star s I T e) :
    e.1 ∈ I ∧ e.2 ∈ I := by
  obtain ⟨x,y⟩ := e
  simp only [star,Pi.add_apply,spokes_eval] at he
  by_cases hx : x = s
  · subst x
    by_cases hy : y ∈ I
    · exact ⟨hs,hy⟩
    · simp [hy,mt (@ht y) hy] at he
  · simp [hx] at he

theorem spokes_cross (ha : s ∉ A) (B : Finset V) :
    crossCount A (spokes s B) = (B ∩ A).card := by
  unfold crossCount spokes
  rw [sum_comm]
  simp only [unit_sum]
  have h (x : V) : (s,x) ∈ (pairs V).cut A ↔ x ∈ A := by
    rw [adj_cross (r := s) (s := x) (Or.inl ⟨rfl,rfl⟩)]
    simp [ha]
  simp only [h]
  rw [← sum_filter,filter_mem_eq_inter]
  simp

theorem spokes_size (s : V) (B : Finset V) :
    (∑ e, spokes s B e) = B.card := by
  simp only [spokes]
  rw [sum_comm]
  simp [unit_sum]

theorem star_size (s : V) (ht : T ⊆ I) : (∑ e, star s I T e) ≤ 3 * I.card := by
  simp only [star,Pi.add_apply,sum_add_distrib,spokes_size]
  have := card_le_card ht
  omega

theorem Phi.euler_augmented (p : Phi I T P W n) (hs : s ∈ I) (ht : T ⊆ I) :
    Walk (pairs V) s s W (n + star s I T) := by
  have he (A : Finset V) (ha : s ∉ A) : Even (crossCount A (n + star s I T)) := by
    rw [Nat.even_iff,star,cross_add,cross_add,cross_add,spokes_cross ha,spokes_cross ha]
    have := p.parity A
    omega
  apply Tour.euler
  refine ⟨p.roots hs,?_,?_,?_⟩
  · intro e h
    simp only [Pi.add_apply] at h
    by_cases hn : 0 < n e
    · exact p.support e hn
    obtain ⟨a,b⟩ := star_support hs ht (e := e) (by omega)
    exact ⟨p.roots a,p.roots b⟩
  · intro A ha x hx hw
    change 0 < crossCount A (n + star s I T)
    rw [star,cross_add,cross_add,cross_add,spokes_cross ha,spokes_cross ha]
    by_contra! h
    have hz : Shut n A := zero_closed (by change crossCount A n = 0; omega)
    have hh : Disjoint A I := by
      rw [disjoint_iff_inter_eq_empty,inter_comm,← card_eq_zero]
      omega
    exact disjoint_left.mp (p.anchored A hz hh) hx hw
  · intro A
    by_cases ha : s ∈ A
    · have h := he Aᶜ (by simpa)
      rw [crossCount,cut_compl] at h
      exact h
    exact he _ ha

end PCTSP.RoutingReduction
