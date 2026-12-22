module

public import PCTSP.EJBasic

@[expose] public section

/-!
# Integral case of the odd-cut dominant

A minimal cover of the odd cuts is already a join. Each retained edge
has a witness odd cut met by that edge alone. Toggling a witness cuts
the number of remaining incidences by one and reverses the parity of
the terminal count. This proves the claim without any graph simplicity
or connectivity assumption.
-/

namespace PCTSP.EJ
open Finset Model
open scoped symmDiff

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
  {g : Graph V E} {T S A : Finset V} {H J : Finset E}

omit [DecidableEq E] [Fintype E] in
theorem terminal_xor (T S A : Finset V) :
    (T ∩ (S ∆ A)).card % 2 = ((T ∩ S).card + (T ∩ A).card) % 2 := by
  let X := T ∩ S
  let Y := T ∩ A
  have he : T ∩ (S ∆ A) = (X \ Y) ∪ (Y \ X) := by
    ext x
    simp only [X,Y,mem_inter,mem_symmDiff,mem_union,mem_sdiff]
    by_cases h : x ∈ T <;> simp [h]
  have hdis : Disjoint (X \ Y) (Y \ X) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [he,card_union_of_disjoint hdis]
  have hx := card_sdiff_add_card_inter X Y
  have hy := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at hy
  change _ = (X.card + Y.card) % 2
  omega

omit [DecidableEq E] in
theorem cut_xor (g : Graph V E) (S A : Finset V) (e : E) :
    e ∈ g.cut (S ∆ A) ↔
      (e ∈ g.cut S ∧ e ∉ g.cut A) ∨ (e ∈ g.cut A ∧ e ∉ g.cut S) := by
  by_cases hs : g.a e ∈ S <;> by_cases ht : g.b e ∈ S <;>
    by_cases ha : g.a e ∈ A <;> by_cases hb : g.b e ∈ A <;>
    simp [Graph.cut,mem_symmDiff,hs,ht,ha,hb]

def Covers (g : Graph V E) (T : Finset V) (H : Finset E) : Prop :=
  ∀ S, oddCut T S → (H ∩ g.cut S).Nonempty

private theorem toggle {e : E} (he : e ∈ J ∩ g.cut S) (ha : J ∩ g.cut A = {e}) :
    J ∩ g.cut (S ∆ A) = (J ∩ g.cut S).erase e := by
  ext f
  rw [mem_inter,cut_xor,mem_erase,mem_inter]
  by_cases hf : f ∈ J
  · have hh : f ∈ g.cut A ↔ f = e := by
      have h := Finset.ext_iff.mp ha f
      simpa [hf] using h
    by_cases h : f = e
    · subst f
      simp [hh,(mem_inter.mp he).2]
    · simp [hf,hh,h]
  · simp [hf]

theorem join_of_witnesses (hcov : Covers g T J)
    (hw : ∀ e ∈ J, ∃ A, oddCut T A ∧ J ∩ g.cut A = {e}) : Join g T J := by
  intro S
  suffices ∀ m : ℕ, ∀ B : Finset V, (J ∩ g.cut B).card = m →
      m % 2 = (T ∩ B).card % 2 from this _ S rfl
  intro m
  induction m with
  | zero =>
    intro B hB
    have h : ¬ oddCut T B := fun h => (hcov B h).ne_empty (card_eq_zero.mp hB)
    rw [oddCut,Nat.odd_iff] at h
    omega
  | succ m ih =>
    intro B hB
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (J ∩ g.cut B).card by omega)
    obtain ⟨A,ha,hh⟩ := hw e (mem_inter.mp he).1
    have h := ih (B ∆ A) (by rw [toggle he hh,card_erase_of_mem he,hB]; rfl)
    rw [terminal_xor] at h
    rw [oddCut,Nat.odd_iff] at ha
    omega

/-- An odd-cut cover contains a join, obtained by pruning redundant edges. -/
theorem prune (h : Covers g T H) : ∃ J ⊆ H, Join g T J := by
  classical
  let F := H.powerset.filter (Covers g T)
  obtain ⟨J,hJ,hmin⟩ := F.exists_min_image Finset.card ⟨H,mem_filter.mpr ⟨mem_powerset_self _,h⟩⟩
  obtain ⟨hj,hcov⟩ := mem_filter.mp hJ
  have hsub := mem_powerset.mp hj
  refine ⟨J,hsub,join_of_witnesses hcov ?_⟩
  intro e he
  have hn : ¬ Covers g T (J.erase e) := by
    intro hh
    exact (not_lt_of_ge (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset _ _).trans hsub),hh⟩))) (card_erase_lt_of_mem he)
  unfold Covers at hn
  push_neg at hn
  obtain ⟨S,hs,hh⟩ := hn
  have only (f : E) (hf : f ∈ J ∩ g.cut S) : f = e := by
    obtain ⟨hj',hs'⟩ := mem_inter.mp hf
    by_contra hne
    have hm := mem_inter.mpr ⟨mem_erase.mpr ⟨hne,hj'⟩,hs'⟩
    exact (by simpa [hh] using hm : False)
  obtain ⟨f,hf⟩ := hcov S hs
  have he' : e ∈ J ∩ g.cut S := only f hf ▸ hf
  exact ⟨S,hs,Subset.antisymm (fun a ha => mem_singleton.mpr (only a ha))
    (singleton_subset_iff.mpr he')⟩

theorem positive_cover {z : E → ℚ} (hz : Feas g T z) :
    Covers g T (univ.filter fun e => 0 < z e) := by
  intro S hs
  by_contra h
  have hm : mass z (g.cut S) ≤ 0 := by
    apply sum_nonpos
    intro e he
    exact le_of_not_gt fun h' => h ⟨e,mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,h'⟩,he⟩⟩
  exact (not_le_of_gt zero_lt_one) ((hz.2 S hs).trans hm)

theorem integral {z : E → ℚ} (hz : Feas g T z) (hint : ∀ e, 0 < z e → 1 ≤ z e) :
    Dist g T z := by
  obtain ⟨J,hJ,hj⟩ := prune (positive_cover hz)
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => J,fun _ => zero_le_one,
    by simp, fun _ _ => hj,?_⟩
  intro e
  by_cases h : e ∈ J
  · simpa [ind,h] using hint e (mem_filter.mp (hJ h)).2
  · simpa [ind,h] using hz.1 e

end PCTSP.EJ

