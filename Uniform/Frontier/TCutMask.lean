module

public import Uniform.Frontier.TCutProgram

@[expose] public section

/-!
Mask operations implement the set operations in the uncrossing proof.
The first two terminals follow the input labelling. No relation between
that order and the abstract linear order on the vertices is needed.
-/
namespace WTAP.Frontier.ParityCut
open WTAP.Time WTAP.Local.Separation Flow

variable {V K : Type} {n m : ℕ} [LinearOrder V] (v : V ≃ Fin n)

theorem fit_mask (T : Finset V) : fit n (mask v T) = mask v T := by
  apply Codec.tabulate
  intro i
  obtain ⟨x,rfl⟩ := v.surjective i
  rw [mask_get]
  simp

theorem fit_nil : fit n [] = mask v ∅ := by
  apply Codec.tabulate
  intro i
  simp

theorem inside_mask (T A : Finset V) :
    inside n (mask v T) (mask v A) = mask v (T ∩ A) := by
  apply Codec.tabulate
  intro i
  obtain ⟨x,rfl⟩ := v.surjective i
  rw [mask_get,mask_get]
  simp

theorem erase_mask (T : Finset V) (x : V) :
    erase n (mask v T) (v x).val = mask v (T.erase x) := by
  apply Codec.tabulate
  intro i
  obtain ⟨y,rfl⟩ := v.surjective i
  rw [mask_get]
  simp [← Fin.ext_iff]

theorem terminals_set (T : Finset V) :
    (terminals (mask v T)).toFinset = T.image fun i => (v i).val := by
  ext j
  simp only [terminals,List.mem_toFinset,List.mem_filter,List.mem_range,Finset.mem_image]
  rw [show (mask v T).length = n from List.length_ofFn]
  constructor
  · rintro ⟨hj,h⟩
    obtain ⟨x,hx⟩ := v.surjective ⟨j,hj⟩
    have he : (v x).val = j := congrArg Fin.val hx
    rw [← he,mask_get,decide_eq_true_eq] at h
    exact ⟨x,h,he⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(v x).isLt, by rw [mask_get]; exact decide_eq_true hx⟩

theorem count_mask (T : Finset V) : count (mask v T) = T.card := by
  have hn : (terminals (mask v T)).Nodup := List.nodup_range.filter _
  rw [count,← List.toFinset_card_of_nodup hn,terminals_set]
  exact Finset.card_image_of_injective _ (Fin.val_injective.comp v.injective)

theorem select_pair (T : Finset V) (ht : 2 ≤ T.card) :
    ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ first (mask v T) = (v s).val ∧ second (mask v T) = (v t).val := by
  let L := terminals (mask v T)
  have he : L.length = T.card := count_mask v T
  have hn : L.Nodup := List.nodup_range.filter _
  let a : Fin L.length := ⟨0,by omega⟩
  let b : Fin L.length := ⟨1,by omega⟩
  have h (i : Fin L.length) : ∃ x ∈ T, (v x).val = L.get i := by
    exact Finset.mem_image.mp (by rw [← terminals_set,List.mem_toFinset]; exact List.get_mem _ _)
  obtain ⟨s,hs,es⟩ := h a
  obtain ⟨t,ht,et⟩ := h b
  refine ⟨s,hs,t,ht,?_,?_,?_⟩
  · rintro rfl
    have := List.nodup_iff_injective_get.mp hn (es.symm.trans et)
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val this)
  · rw [first,List.getD_eq_getElem _ _ a.isLt,es]
    rfl
  · rw [second,List.getD_eq_getElem _ _ b.isLt,et]
    rfl

variable [Fintype V]

theorem opposite_mask (A : Finset V) : opposite (mask v A) = mask v Aᶜ := by
  simp [opposite,Flow.mask,List.map_ofFn,Function.comp_def]

theorem project_mask (A : Finset V) (s : V) (X : Finset V) :
    project n (mask v A) (v s).val (mask v X) = mask v (TCut.project A s X) := by
  rw [project,mask_get]
  by_cases h : s ∈ X <;> simp [h,TCut.project,opposite_mask,inside_mask]

variable (G : Graph V K) (w : K → ℕ) (k : K ≃ Fin m) [Fintype K]

omit [Fintype V] in
theorem capacity_mask (X : Finset V) :
    capacity (encode G w v k) (mask v X) = TCut.value G w X := by
  rw [capacity,encode,List.map_ofFn,List.sum_ofFn,TCut.value]
  refine Eq.trans ?_ (Equiv.sum_comp k.symm _)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply,mask_get,TCut.edge]
  by_cases h₁ : G.ends (k.symm i) false ∈ X <;>
    by_cases h₂ : G.ends (k.symm i) true ∈ X <;> simp [h₁,h₂]

#print axioms select_pair
#print axioms capacity_mask
end WTAP.Frontier.ParityCut
