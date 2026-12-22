module

public import PCTSP.Basic

@[expose] public section

/-!
Select the parity subset by toggling a path to a mark for each terminal.
The proof needs only connectivity to a mark, not uniqueness of this path.
-/

namespace PCTSP.First
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Undirected reachability using only F-edges. -/
inductive Reach (g : Graph V E) (F : Finset E) : V → V → Prop
  | refl (v : V) : Reach g F v v
  | step {v u w : V} {e : E} (he : e ∈ F)
      (edge : (g.a e = v ∧ g.b e = u) ∨ (g.a e = u ∧ g.b e = v))
      (rest : Reach g F u w) : Reach g F v w

private def flipEdge (I : Finset E) (e : E) := if e ∈ I then I.erase e else insert e I

omit [Fintype E] in
private theorem flip_subset {I F : Finset E} {e : E} (h : I ⊆ F) (he : e ∈ F) :
    flipEdge I e ⊆ F := by
  unfold flipEdge
  split
  · exact Subset.trans (erase_subset _ _) h
  · exact insert_subset he h

omit [Fintype E] in
private theorem flip_mod (I D : Finset E) (e : E) :
    (flipEdge I e ∩ D).card % 2 = ((I ∩ D).card + if e ∈ D then 1 else 0) % 2 := by
  by_cases hd : e ∈ D
  · rw [ite_eq_left hd]
    by_cases h : e ∈ I
    · have h' : (flipEdge I e ∩ D) = (I ∩ D).erase e := by
        ext f
        simp [flipEdge, h, and_assoc]
      rw [h']
      have := card_erase_add_one (mem_inter.mpr ⟨h, hd⟩)
      omega
    · have h' : (flipEdge I e ∩ D) = insert e (I ∩ D) := by
        ext f
        by_cases hf : f = e <;> simp [flipEdge, h, hf, hd]
      rw [h', card_insert_of_notMem (by simp [h])]
  · have h' : flipEdge I e ∩ D = I ∩ D := by
      ext f
      by_cases hf : f = e <;> by_cases he : e ∈ I <;> simp [flipEdge, hf, he, hd]
    simp [hd, h']

theorem Reach.toggle {g : Graph V E} {F : Finset E} {v w : V}
    (path : Reach g F v w) {I : Finset E} (h : I ⊆ F) :
    ∃ J ⊆ F, ∀ S : Finset V, w ∉ S →
      (J ∩ g.cut S).card % 2 =
        ((I ∩ g.cut S).card + if v ∈ S then 1 else 0) % 2 := by
  induction path generalizing I with
  | refl v => exact ⟨I, h, fun S hs => by simp [hs]⟩
  | @step v u w e he edge _ ih =>
    obtain ⟨J, hJ, hcut⟩ := ih (flip_subset h he)
    refine ⟨J, hJ, fun S hs => ?_⟩
    rw [hcut S hs]
    have hflip := flip_mod I (g.cut S) e
    have hc : e ∈ g.cut S ↔ (v ∈ S ∧ u ∉ S) ∨ (u ∈ S ∧ v ∉ S) := by
      rcases edge with ⟨hv, hu⟩ | ⟨hu, hv⟩ <;> simp [Graph.cut, hv, hu, or_comm]
    by_cases hv : v ∈ S <;> by_cases hu : u ∈ S <;>
      simp only [hc, hv, hu, not_true_eq_false, not_false_eq_true,
        and_true, true_and, false_and, and_false, or_false, or_true, ite_true, ite_false] at hflip ⊢ <;>
      omega

/-- All cuts away from the marks have the demanded parity. -/
theorem lowParity {g : Graph V E} {F : Finset E} {R T : Finset V}
    (paths : ∀ v ∈ T, ∃ w ∈ R, Reach g F v w) :
    ∃ I ⊆ F, ∀ S : Finset V, Disjoint R S →
      (I ∩ g.cut S).card % 2 = (T ∩ S).card % 2 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, fun S _ => by simp⟩
  | @insert v T hv ih =>
    obtain ⟨I, hI, parity⟩ := ih fun u hu => paths u (mem_insert_of_mem hu)
    obtain ⟨w, hw, path⟩ := paths v (mem_insert_self _ _)
    obtain ⟨J, hJ, toggle⟩ := path.toggle hI
    refine ⟨J, hJ, fun S hs => ?_⟩
    rw [toggle S (disjoint_left.mp hs hw)]
    have hp := parity S hs
    by_cases h : v ∈ S
    · have h' : insert v T ∩ S = insert v (T ∩ S) := by
        ext u
        by_cases hu : u = v <;> simp [hu, h]
      rw [h', card_insert_of_notMem (by simp [hv]), ite_eq_left h]
      omega
    · have h' : insert v T ∩ S = T ∩ S := by
        ext u
        by_cases hu : u = v <;> simp [hu, h]
      rw [h', ite_eq_right h, add_zero, hp]

end PCTSP.First
