module

public import PCTSP.RoutingContactV13

@[expose] public section

/-! Any prescribed family admits a bounded refinement with enough
junctions to preserve every connection among a distinguished set H. -/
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

def Lifts (ps : List (V × V)) (n : V × V → ℕ) :=
  ∀ A, Stable ps A → ∃ D, Shut n D ∧ ∀ x ∈ pins ps, (x ∈ D ↔ x ∈ A)

theorem glue {a : V} {D : Finset V}
    (hu : ∀ e, 0 < u e → e.1 ∈ X ∧ e.2 ∈ X)
    (hv : ∀ e, 0 < v e → e.1 ∈ Y ∧ e.2 ∈ Y)
    (hd : Shut v D) (hc : ∀ x ∈ X ∩ Y, (x ∈ D ↔ a ∈ A)) :
    ∃ B, Shut (u+v) B ∧ (∀ x ∈ X, x ∈ B ↔ a ∈ A) ∧ (∀ x ∈ Y, x ∈ B ↔ x ∈ D) := by
  let B := (if a ∈ A then X else ∅) ∪ (Y ∩ D)
  have hl (x : V) (hx : x ∈ X) : x ∈ B ↔ a ∈ A := by
    by_cases h : a ∈ A
    · simp [B,h,hx]
    by_cases hy : x ∈ Y
    · have h' := mt (hc x (mem_inter.mpr ⟨hx,hy⟩)).mp h
      simp [B,h,h']
    simp [B,h,hy]
  have hr (x : V) (hy : x ∈ Y) : x ∈ B ↔ x ∈ D := by
    by_cases hx : x ∈ X
    · exact (hl _ hx).trans (hc x (mem_inter.mpr ⟨hx,hy⟩)).symm
    by_cases h : a ∈ A <;> simp [B,h,hx,hy]
  refine ⟨B,(shut_add _ _ _).mpr ⟨?_,?_⟩,hl,hr⟩
  · intro e he
    exact (hl _ (hu _ he).1).trans (hl _ (hu _ he).2).symm
  · intro e he
    exact (hr _ (hv _ he).1).trans ((hd _ he).trans (hr _ (hv _ he).2).symm)

theorem refine_walks (p : Paths (pairs V) ps W n) (H : Finset V)
    (hk : H.card + ps.length^2 ≤ k) :
    ∃ qs, Paths (pairs V) qs W n ∧ qs.length ≤ ps.length*(k+1) ∧
      H ∩ W ⊆ pins qs ∧ Lifts qs n := by
  induction p generalizing H with
  | nil => exact ⟨[],.nil,by simp,by simp,fun A _ => ⟨A,by simp [Shut,Closed],fun _ _ => Iff.rfl⟩⟩
  | @cons a b X Y u v ps w tail ih =>
    obtain ⟨B,hB,hc,hmem⟩ := contacts tail X
    have hh : (H ∪ B).card + ps.length^2 ≤ k := by
      rw [List.length_cons] at hk
      have hh := card_union_le H B
      nlinarith
    obtain ⟨qs,q,hq,hcover,hleft⟩ := pin_walk (orient w) (H ∪ B)
    obtain ⟨rs,r,hr,hcover',hright⟩ := ih _ hh
    refine ⟨qs ++ rs,paths_append q r,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,add_comm]
      omega
    · rw [pins_append,inter_union_distrib_left]
      exact union_subset_union ((inter_subset_inter subset_union_left Subset.rfl).trans hcover)
        ((inter_subset_inter subset_union_left Subset.rfl).trans hcover')
    intro A ha
    have hl := hleft A (fun x hx => ha x (List.mem_append_left _ hx))
    obtain ⟨D,hd,he⟩ := hright A (fun x hx => ha x (List.mem_append_right _ hx))
    have hag (x : V) (hx : x ∈ X ∩ Y) : x ∈ D ↔ a ∈ A := by
      obtain ⟨z,hz,hxz⟩ := hmem D hd x hx
      obtain ⟨hzx,hzy⟩ := mem_inter.mp (hB hz)
      have hz' : z ∈ H ∪ B := mem_union_right _ hz
      exact hxz.trans ((he z (hcover' (mem_inter.mpr ⟨hz',hzy⟩))).trans
        (hl z (hcover (mem_inter.mpr ⟨hz',hzx⟩))))
    obtain ⟨E,hE,hx,hy⟩ := glue (u := u) (fun _ => (orient w).support _)
      (fun _ => path_support tail) hd hag
    refine ⟨E,hE,?_⟩
    rw [pins_append]
    intro x h
    rcases mem_union.mp h with h|h
    · exact (hx x (pins_sub q h)).trans (hl _ h).symm
    · exact (hy x (pins_sub r h)).trans (he _ h)

def widthPhi (k : ℕ) := (1+3*k) * (k + (1+3*k)^2 + 1)

theorem Phi.refinement (p : Phi I T P W n) (hne : I.Nonempty) (ht : T ⊆ I)
    (hk : I.card ≤ k) :
    ∃ qs, Paths (pairs V) qs W n ∧ qs.length ≤ widthPhi k ∧ I ⊆ pins qs ∧ Lifts qs n := by
  obtain ⟨ps,hp,_,hl⟩ := p.initial hne ht
  have hl' : ps.length ≤ 1+3*k := by omega
  obtain ⟨qs,q,hq,hc,he⟩ := refine_walks hp I (Nat.add_le_add hk (Nat.pow_le_pow_left hl' 2))
  rw [inter_eq_left.mpr p.roots] at hc
  exact ⟨qs,q,hq.trans (Nat.mul_le_mul_right _ hl'),hc,he⟩

end PCTSP.RoutingReduction
