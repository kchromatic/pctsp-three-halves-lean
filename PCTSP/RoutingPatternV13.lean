module

public import PCTSP.RoutingRefineV13

@[expose] public section

/-! A test on terminal patterns. Only subsets of the bounded set of pins
are inspected. Validity is inherited by every realization of the pairs. -/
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

def Pattern (I T : Finset V) (P : Finset (Finset V)) (ps : List (V × V)) :=
  I ⊆ pins ps ∧ ∀ A ∈ (pins ps).powerset,
    crossCount A (directAnswer ps).used % 2 = (T ∩ A).card % 2 ∧
    (Stable ps A → (A ∩ I = ∅ → A = ∅) ∧ ∀ D ∈ P, SameSide A D)

set_option synthInstance.maxSize 4096 in
instance (I T : Finset V) (P : Finset (Finset V)) (ps : List (V × V)) :
    Decidable (Pattern I T P ps) := by
  unfold Pattern Stable SameSide
  infer_instance

theorem parity_pins (p : Paths (pairs V) ps W n) (A B : Finset V)
    (h : ∀ x ∈ pins ps, (x ∈ A ↔ x ∈ B)) :
    crossCount A n % 2 = crossCount B (directAnswer ps).used % 2 := by
  induction p with
  | nil => simp [crossCount,directAnswer,emptyAnswer]
  | @cons a b X Y u v ps w _ ih =>
    rw [pins] at h
    have ha := h a (by simp)
    have hb := h b (by simp)
    specialize ih (fun x hx => h x (mem_insert_of_mem (mem_insert_of_mem hx)))
    have eq : Odd (crossCount A u) ↔ Odd (crossCount B (unitEdge (a,b))) := by
      have hw : Walk (pairs V) a b {a,b} (unitEdge (a,b)) := Walk.one (Or.inl ⟨rfl,rfl⟩)
      rw [crossCount,crossCount,(orient w).parity,hw.parity,ha,hb]
    simp only [Nat.odd_iff] at eq
    simp only [directAnswer,cross_add]
    omega

theorem stable_restrict (p : Paths (pairs V) ps W n)
    (ha : Shut n A) :
    Stable ps (A ∩ pins ps) ∧ (Disjoint A (pins ps) → Disjoint A W) := by
  have hh : Stable ps A ∧ (Disjoint A (pins ps) → Disjoint A W) := by
    induction p with
    | nil => simp [Stable]
    | @cons a b X Y u v ps w _ ih =>
      obtain ⟨hu,hv⟩ := (shut_add _ _ _).mp ha
      obtain ⟨hstable,hd⟩ := ih hv
      have hx := walk_closed (orient w) hu
      constructor
      · intro e he
        rcases List.mem_cons.mp he with rfl|he
        · exact (hx b (orient w).finish).symm
        · exact hstable e he
      · rw [pins]
        intro h
        have h' := hd (disjoint_left.mpr fun x ha hx =>
          disjoint_left.mp h ha (mem_insert_of_mem (mem_insert_of_mem hx)))
        refine disjoint_left.mpr ?_
        intro x ha hx'
        rcases mem_union.mp hx' with hX|hY
        · exact disjoint_left.mp h ((hx x hX).mp ha) (mem_insert_self _ _)
        · exact disjoint_left.mp h' ha hY
  refine ⟨?_,hh.2⟩
  intro e he
  have hm : e.1 ∈ pins ps ∧ e.2 ∈ pins ps := by
    clear * - he
    induction ps with
    | nil => simp at he
    | cons f ps ih =>
      obtain ⟨x,y⟩ := f
      rcases List.mem_cons.mp he with rfl|he
      · simp [pins]
      · simp [pins,(ih he).1,(ih he).2]
  simpa [hm.1,hm.2] using hh.1 e he

theorem pattern_sound (hp : Pattern I T P ps) (ht : T ⊆ I) (hP : ∀ D ∈ P, D ⊆ I)
    (p : Paths (pairs V) ps W n) : Phi I T P W n := by
  have hc (A : Finset V) := hp.2 (A ∩ pins ps) (mem_powerset.mpr inter_subset_right)
  refine ⟨hp.1.trans (pins_sub p),fun _ => path_support p,?_,?_,?_⟩
  · intro A
    rw [parity_pins p A (A ∩ pins ps) (by intro x hx; simp [hx]),(hc A).1,
      ← inter_assoc,inter_eq_left.mpr (inter_subset_left.trans (ht.trans hp.1))]
  · intro A ha hi
    obtain ⟨hs,hd⟩ := stable_restrict p ha
    apply hd
    exact disjoint_iff_inter_eq_empty.mpr (((hc A).2 hs).1 (disjoint_iff_inter_eq_empty.mp (hi.mono_left inter_subset_left)))
  · intro A ha D hD x hx y hy
    have hh := ((hc A).2 (stable_restrict p ha).1).2 D hD x hx y hy
    simpa [hp.1 (hP _ hD hx),hp.1 (hP _ hD hy)] using hh

theorem pattern_complete (p : Phi I T P W n)
    (hP : ∀ D ∈ P, D ⊆ I) (q : Paths (pairs V) ps W n) (hi : I ⊆ pins ps)
    (hl : Lifts ps n) : Pattern I T P ps := by
  refine ⟨hi,fun A ha => ⟨?_,?_⟩⟩
  · rw [← parity_pins q A A (by simp),p.parity]
  intro hs
  obtain ⟨B,hb,hc⟩ := hl A hs
  constructor
  · intro hd
    have hd := disjoint_iff_inter_eq_empty.mpr hd
    have hbi : Disjoint B I := disjoint_left.mpr fun x hx hx' =>
      disjoint_left.mp hd ((hc x (hi hx')).mp hx) hx'
    apply eq_empty_of_forall_notMem
    intro x hx
    have hm := mem_powerset.mp ha hx
    exact disjoint_left.mp (p.anchored _ hb hbi) ((hc x hm).mpr hx) (pins_sub q hm)
  · intro D hD x hx y hy
    rw [← hc x (hi (hP _ hD hx)),← hc y (hi (hP _ hD hy)),p.groups B hb D hD x hx y hy]

end PCTSP.RoutingReduction
