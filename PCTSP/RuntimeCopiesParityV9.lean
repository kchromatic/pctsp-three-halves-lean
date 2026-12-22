module

public import PCTSP.ExecutableSupplementV7

@[expose] public section

namespace PCTSP.RuntimeCopies
open Finset ExecutableSupplementV7

variable {E V : Type} [DecidableEq E]

/-- Symmetric difference, in the same form that the Boolean mask compiler
uses; repeated occurrences of an edge cancel modulo two. -/
def xorSet (I J : Finset E) : Finset E := (I \ J) ∪ (J \ I)

def signature : List E → Finset E
  | [] => ∅
  | e :: es => xorSet (signature es) {e}

theorem xorSet_subset {I J F : Finset E} (hI : I ⊆ F) (hJ : J ⊆ F) :
    xorSet I J ⊆ F :=
  union_subset (sdiff_subset.trans hI) (sdiff_subset.trans hJ)

theorem xorSet_card_mod (I J : Finset E) :
    (xorSet I J).card % 2 = (I.card+J.card)%2 := by
  have hd : Disjoint (I \ J) (J \ I) := by
    exact disjoint_left.mpr fun e hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  unfold xorSet
  rw [card_union_of_disjoint hd]
  have hI := card_sdiff_add_card_inter I J
  have hJ := card_sdiff_add_card_inter J I
  rw [inter_comm J I] at hJ
  omega

theorem xorSet_inter (I J D : Finset E) :
    xorSet I J ∩ D = xorSet (I ∩ D) (J ∩ D) := by
  ext e
  by_cases hi : e ∈ I <;> by_cases hj : e ∈ J <;> by_cases hd : e ∈ D <;>
    simp [xorSet,hi,hj,hd]

theorem xorSet_cut_mod (I J D : Finset E) :
    (xorSet I J ∩ D).card % 2 = ((I ∩ D).card+(J ∩ D).card)%2 := by
  rw [xorSet_inter,xorSet_card_mod]

theorem signature_subset (F : Finset E) (es : List E) (h : ∀ e ∈ es, e ∈ F) :
    signature es ⊆ F := by
  induction es with
  | nil => exact empty_subset _
  | cons e es ih =>
    exact xorSet_subset (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)))
      (singleton_subset_iff.mpr (h e List.mem_cons_self))

section Path
variable [DecidableEq V] [Fintype E] {g : Graph V E} {F : Finset E}

/-- Cut parity of a path signature depends only on the two endpoint
memberships. No simplicity or edge-disjointness hypothesis is needed. -/
theorem signature_path {u w : V} {es : List E} (p : Path g F u w es) :
    signature es ⊆ F ∧ ∀ S : Finset V, w ∉ S →
      (signature es ∩ g.cut S).card % 2 = if u ∈ S then 1 else 0 := by
  induction p with
  | refl v =>
    exact ⟨empty_subset _,fun S hs => by simp [signature,hs]⟩
  | @step v u w e es he edge p ih =>
    obtain ⟨hsub,hcut⟩ := ih
    refine ⟨xorSet_subset hsub (singleton_subset_iff.mpr he),?_⟩
    intro S hs
    rw [signature,xorSet_cut_mod]
    have htail := hcut S hs
    have hc : e ∈ g.cut S ↔ (v ∈ S ∧ u ∉ S) ∨ (u ∈ S ∧ v ∉ S) := by
      rcases edge with ⟨hv,hu⟩|⟨hu,hv⟩ <;> simp [Graph.cut,hv,hu,or_comm]
    have hsing : (({e} : Finset E) ∩ g.cut S).card = if e ∈ g.cut S then 1 else 0 := by
      by_cases h : e ∈ g.cut S
      · rw [inter_eq_left.mpr (singleton_subset_iff.mpr h)]
        simp [h]
      · have hh : Disjoint ({e} : Finset E) (g.cut S) := by simpa using h
        rw [disjoint_iff_inter_eq_empty.mp hh]
        simp [h]
    rw [hsing]
    by_cases hv : v ∈ S <;> by_cases hu : u ∈ S <;> simp [hc,hv,hu] at htail ⊢ <;> omega

theorem signature_spec {u w : V} {es : List E} (R : Finset V)
    (p : Path g F u w es) (hw : w ∈ R) :
    signature es ⊆ F ∧ ∀ S : Finset V, Disjoint R S →
      (signature es ∩ g.cut S).card % 2 = if u ∈ S then 1 else 0 :=
  ⟨(signature_path p).1,fun S h => (signature_path p).2 S (disjoint_left.mp h hw)⟩

end Path

#print axioms signature_spec
#print axioms xorSet_cut_mod
end PCTSP.RuntimeCopies
