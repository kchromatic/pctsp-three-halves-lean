module

public import PCTSP.RoutingRemoveV13

@[expose] public section

/-! Recording intersections between different walks. One representative
per intersecting tail walk suffices to glue closed shores. -/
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

def pins : List (V × V) → Finset V
  | [] => ∅
  | (a,b)::ps => insert a (insert b (pins ps))

def Stable (ps : List (V × V)) (A : Finset V) :=
  ∀ p ∈ ps, p.1 ∈ A ↔ p.2 ∈ A

theorem pins_append (ps qs : List (V × V)) : pins (ps ++ qs) = pins ps ∪ pins qs := by
  induction ps with
  | nil => simp [pins]
  | cons p ps ih => obtain ⟨a,b⟩ := p; simp [pins,ih]

theorem pins_sub (p : Paths (pairs V) ps W n) : pins ps ⊆ W := by
  induction p with
  | nil => simp [pins]
  | cons w _ ih =>
    rw [pins]
    exact insert_subset (mem_union_left _ (orient w).start)
      (insert_subset (mem_union_left _ (orient w).finish) (ih.trans subset_union_right))

theorem shut_add (u v : V × V → ℕ) (A : Finset V) :
    Shut (u+v) A ↔ Shut u A ∧ Shut v A := by
  constructor
  · intro h
    exact ⟨fun e he => h e (by simp only [Pi.add_apply]; omega),
      fun e he => h e (by simp only [Pi.add_apply]; omega)⟩
  · rintro ⟨hu,hv⟩ e he
    simp only [Pi.add_apply] at he
    by_cases h : 0 < u e
    · exact hu e h
    exact hv e (by omega)

theorem walk_closed (w : Walk (pairs V) s t W n) (ha : Shut n A) :
    ∀ x ∈ W, x ∈ A ↔ s ∈ A := by
  induction w with
  | stay a => simp
  | @step a b t e X n adj _ ih =>
    obtain ⟨hu,hn⟩ := (shut_add _ _ _).mp ha
    have hh := hu e (by simp [unitEdge])
    have hab : b ∈ A ↔ a ∈ A := by
      rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hh.symm
      · exact hh
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · rfl
    · exact (ih hn x hx).trans hab

theorem contacts (p : Paths (pairs V) ps W n) (X : Finset V) :
    ∃ B ⊆ X ∩ W, B.card ≤ ps.length ∧ ∀ A, Shut n A →
      ∀ x ∈ X ∩ W, ∃ b ∈ B, (x ∈ A ↔ b ∈ A) := by
  induction p with
  | nil => exact ⟨∅,by simp,by simp,by simp⟩
  | @cons a b U Y u v ps w _ ih =>
    obtain ⟨B,hB,hc,hmem⟩ := ih
    rw [inter_union_distrib_left]
    by_cases h : (X ∩ U).Nonempty
    · obtain ⟨z,hz⟩ := h
      refine ⟨insert z B,insert_subset (mem_union_left _ hz) (hB.trans subset_union_right),
        (card_insert_le _ _).trans (Nat.succ_le_succ hc),?_⟩
      intro A ha x hx
      obtain ⟨hu,hv⟩ := (shut_add _ _ _).mp ha
      rcases mem_union.mp hx with hx|hx
      · have hw := walk_closed (orient w) hu
        exact ⟨z,mem_insert_self _ _,(hw x (mem_inter.mp hx).2).trans (hw z (mem_inter.mp hz).2).symm⟩
      obtain ⟨y,hy,he⟩ := hmem A hv x hx
      exact ⟨y,mem_insert_of_mem hy,he⟩
    · rw [not_nonempty_iff_eq_empty.mp h,empty_union]
      exact ⟨B,hB,hc.trans (Nat.le_succ _),fun A ha => hmem A ((shut_add _ _ _).mp ha).2⟩

theorem chain_pins (s t : V) (xs : List V) :
    pins (chain s xs t) = insert s (insert t xs.toFinset) := by
  induction xs generalizing s with
  | nil => simp [chain,pins]
  | cons x xs ih =>
    simp only [chain,pins,ih,List.toFinset_cons,insert_idem]
    rw [insert_comm t x]

theorem chain_stable {xs : List V} (ha : Stable (chain s xs t) A) :
    ∀ x ∈ pins (chain s xs t), x ∈ A ↔ s ∈ A := by
  induction xs generalizing s with
  | nil =>
    have h := ha (s,t) (by simp [chain])
    simp [chain,pins,← h]
  | cons a xs ih =>
    have h : s ∈ A ↔ a ∈ A := ha (s,a) (by simp [chain])
    specialize ih (s := a) (fun p hp => ha p (List.mem_cons_of_mem _ hp))
    rw [chain,pins]
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · rfl
    rcases mem_insert.mp hx with rfl|hx
    · exact h.symm
    · exact (ih x hx).trans h.symm

theorem pin_walk (w : Walk (pairs V) s t W n) (H : Finset V) :
    ∃ qs, Paths (pairs V) qs W n ∧ qs.length ≤ H.card+1 ∧ H ∩ W ⊆ pins qs ∧
      ∀ A, Stable qs A → ∀ x ∈ pins qs, (x ∈ A ↔ s ∈ A) := by
  obtain ⟨xs,hx,rfl⟩ := trace w
  let ys := (xs.filter fun x => decide (x ∈ H)).dedup
  have he : ys.toFinset = H ∩ xs.toFinset := by
    ext x; simp [ys,and_comm]
  have hl : ys.length ≤ H.card := by
    rw [← List.toFinset_card_of_nodup (show ys.Nodup from List.nodup_dedup _),he]
    exact card_le_card inter_subset_left
  refine ⟨chain s ys t,split_walk ⟨xs,hx,(List.dedup_sublist _).trans List.filter_sublist,rfl⟩,
    by rw [chain_length]; omega,?_,fun _ h => chain_stable h⟩
  rw [chain_pins,he]
  intro x h
  obtain ⟨hh,hx⟩ := mem_inter.mp h
  rcases mem_insert.mp hx with rfl|hx
  · simp
  exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hh,hx⟩))

end PCTSP.RoutingReduction
