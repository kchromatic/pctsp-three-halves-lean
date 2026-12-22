module

public import PCTSP.RoutingPlansV13

@[expose] public section

/-! A single coordinate of the routing table. The budget of starts plus
crossings is invariant under restriction to the earlier prefix. -/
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

def Small (d : V → V → ℚ) (s : V) (m : V × V → ℕ) (h : ℕ) (A : Finset V) :=
  (∃ t, A = ball d s t) ∧ crossCount A m ≤ h

def Active (d : V → V → ℚ) (s : V) (m : V × V → ℕ) (h : ℕ) (W A : Finset V) :=
  Small d s m h A ∧ (∃ x ∈ W, x ∈ A) ∧ ∃ x ∈ W, x ∉ A

def Width (d : V → V → ℚ) (s : V) (m : V × V → ℕ) (h k : ℕ)
    (ps : List (V × V)) (n : V × V → ℕ) :=
  ∀ A, Small d s m h A → begins A ps + crossCount A n ≤ k+h

theorem small_nested (ha : Small d s m h A) (hb : Small d s m h B) :
    A ⊆ B ∨ B ⊆ A := by
  obtain ⟨⟨a,rfl⟩,_⟩ := ha
  obtain ⟨⟨b,rfl⟩,_⟩ := hb
  rcases le_total (d s a) (d s b) with h|h
  · exact Or.inl (fun _ hv => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hv).2 h⟩)
  · exact Or.inr (fun _ hv => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hv).2 h⟩)

theorem maximal_prefix (d : V → V → ℚ) (s : V) (m : V × V → ℕ) (h : ℕ) (W : Finset V) :
    (∀ B, ¬ Active d s m h W B) ∨
      ∃ A, Active d s m h W A ∧ ∀ B, Active d s m h W B → B ⊆ A := by
  by_cases hn : ∀ B, ¬ Active d s m h W B
  · exact Or.inl hn
  push Not at hn
  obtain ⟨B,hb⟩ := hn
  classical
  let L := univ.filter (Active d s m h W)
  obtain ⟨A,ha,hm⟩ := exists_max_image L card ⟨B,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have ha' := (mem_filter.mp ha).2
  right
  refine ⟨A,ha',fun D hd => ?_⟩
  rcases small_nested hd.1 ha'.1 with e|e
  · exact e
  · exact (eq_of_subset_of_card_le e (hm D (mem_filter.mpr ⟨mem_univ _,hd⟩))).ge

theorem path_support (p : Paths (pairs V) ps W n) (he : 0 < n e) :
    e.1 ∈ W ∧ e.2 ∈ W := by
  induction p with
  | nil => simp at he
  | @cons a b X Y u v ps w _ ih =>
    simp only [Pi.add_apply] at he
    by_cases hu : 0 < u e
    · obtain ⟨ha,hb⟩ := (orient w).support e hu
      exact ⟨mem_union_left _ ha,mem_union_left _ hb⟩
    · obtain ⟨ha,hb⟩ := ih (by omega)
      exact ⟨mem_union_right _ ha,mem_union_right _ hb⟩

theorem cross_zero (p : Paths (pairs V) ps W n) (hw : W ⊆ A) : crossCount A n = 0 := by
  apply sum_eq_zero
  intro e he
  by_contra! h
  obtain ⟨ha,hb⟩ := path_support p (Nat.pos_of_ne_zero h)
  rcases (mem_filter.mp he).2 with ⟨_,h⟩|⟨_,h⟩
  · exact h (hw hb)
  · exact h (hw ha)

theorem width_initial (hl : ps.length ≤ k) (hle : n ≤ m) :
    Width d s m h k ps n := by
  intro A hA
  have ht : crossCount A n ≤ crossCount A m := sum_le_sum (fun e _ => hle e)
  exact Nat.add_le_add ((begins_le _ _).trans hl) (ht.trans hA.2)

theorem width_left (z : Weave ps qs rs j) (hj : Across A j) (hA : Small d s m h A)
    (hq : Paths (pairs V) qs X u) (hx : X ⊆ A)
    (hw : Width d s m h k ps (u+v+j)) :
    qs.length ≤ k+h ∧ Width d s m h k qs u := by
  have step (B : Finset V) (hb : Small d s m h B) (hsub : B ⊆ A) :
      begins B qs + crossCount B u ≤ k+h := by
    have hh := hw B hb
    have he := z.enter hj hsub
    rw [cross_add,cross_add] at hh
    omega
  have hl := step A hA Subset.rfl
  rw [begins_all hq hx] at hl
  refine ⟨by omega,fun B hb => ?_⟩
  rcases small_nested hb hA with h|h
  · exact step B hb h
  rw [cross_zero hq (hx.trans h)]
  have := begins_le B qs
  omega

theorem width_total (z : Weave ps qs rs j) (hj : Across A j) (hA : Small d s m h A)
    (hle : u+v+j ≤ m) (hl : ps.length ≤ k+h) :
    qs.length + rs.length ≤ k+2*h := by
  rw [z.size hj]
  have hc : crossCount A j ≤ crossCount A m := by
    apply sum_le_sum
    intro e _
    have := hle e
    simp only [Pi.add_apply] at this
    omega
  have := hA.2
  omega


theorem inactive_right (ha : ∀ B, Active d s m h W B → B ⊆ A)
    (hy : Y ⊆ W) (hz : Disjoint Y A) : ∀ B, ¬ Active d s m h Y B := by
  rintro B ⟨hb,⟨x,hx,hx'⟩,y,hy',hy''⟩
  have hh := ha B ⟨hb,⟨x,hy hx,hx'⟩,y,hy hy',hy''⟩
  exact disjoint_left.mp hz hx (hh hx')

theorem smaller_left (ha : Active d s m h (X ∪ Y) A) (hx : X ⊆ A) :
    X.card < (X ∪ Y).card := by
  obtain ⟨x,hx',hh⟩ := ha.2.2
  exact card_lt_card ⟨subset_union_left,fun h => hh (hx (h hx'))⟩

theorem inactive_bill (p : Paths (pairs V) ps W n) (hn : ∀ B, ¬ Active d s m h W B) :
    bill d (paidEdges d (insert s I) m h) n = bill d (paidEdges d I m h) n := by
  unfold bill
  rw [paidEdges,biUnion_insert]
  symm
  apply sum_subset subset_union_right
  intro e he he'
  by_cases hz : n e = 0
  · simp [hz]
  obtain ⟨x,hx⟩ := path_support p (Nat.pos_of_ne_zero hz)
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp ((mem_union.mp he).resolve_right he')
  split at ht
  next hsmall =>
    exfalso
    refine hn (ball d s t) ⟨⟨⟨t,rfl⟩,hsmall⟩,?_⟩
    rcases (mem_filter.mp ht).2 with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨⟨_,x,a⟩,_,hx,b⟩
    · exact ⟨⟨_,hx,a⟩,_,x,b⟩
  · simp at ht

theorem bridge_bill (ha : Small d s m h A) (hj : Across A j) :
    bill d (paidEdges d (insert s I) m h) j = travel d j := by
  obtain ⟨⟨t,rfl⟩,hc⟩ := ha
  change _ = bill d univ j
  apply sum_subset (subset_univ _)
  intro e _ he
  have hz : j e = 0 := by
    by_contra! h'
    exact he (paid_cut m _ h (mem_insert_self s I) hc (hj e (Nat.pos_of_ne_zero h')))
  simp [hz]

end PCTSP.RoutingReduction
