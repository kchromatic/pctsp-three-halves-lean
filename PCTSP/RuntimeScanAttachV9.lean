module

public import PCTSP.RuntimeScanBridgeV9

@[expose] public section

/-! Local-to-global attachment for backward replay of a chronological merger log. -/
namespace PCTSP.RuntimeScan
open Finset Model Scan Growth

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V}

theorem merge_no_cut {f : Forest g Q} {A B : Finset V} {e : E}
    (hA : A ∈ f.P) (hB : B ∈ f.P) (he : e ∈ f.D) :
    e ∉ g.cut (A ∪ B) := by
  intro hc
  have ha := f.no_old hA he
  have hb := f.no_old hB he
  simp only [Graph.cut,mem_filter,mem_univ,true_and] at ha hb hc
  simp only [mem_union] at hc
  tauto

theorem guard_insert_region {f : Forest g Q} {A B R : Finset V}
    {F : Finset E} {head : E → V}
    (hA : A ∈ f.P) (hB : B ∈ f.P) (hf : F ⊆ f.D)
    (h : Guard g f.fam R F head) :
    Guard g (insert (A ∪ B) f.fam) R F head := by
  refine ⟨h.ends,?_,?_⟩
  · intro S hs e j he hj
    rcases mem_insert.mp hs with rfl|hs
    · exact (merge_no_cut hA hB (hf he.1) he.2.1).elim
    · exact h.unique S hs e j he hj
  · intro S hs e he
    rcases mem_insert.mp hs with rfl|hs
    · exact (merge_no_cut hA hB (hf he.1) he.2.1).elim
    · exact h.clear S hs e he

theorem attach_global {f : Forest g Q} {A B R W : Finset V} {F : Finset E}
    {head : E → V} {x y : V} {e : E}
    (hA : A ∈ f.P) (hB : B ∈ f.P) (hne : A ≠ B) (hx : x ∈ A) (hy : y ∈ B)
    (hdis : Disjoint A R)
    (hcross : (g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y))
    (hxW : x ∈ W) (hyW : y ∈ W) (hf : F ⊆ f.D)
    (h : Scan.Result g f.fam W (insert x R) F head) :
    ∃ head', Scan.Result g (insert (A ∪ B) f.fam) W R (insert e F) head' := by
  let head' : E → V := fun j => if j = e then x else head j
  have hxe : head' e = x := by simp [head']
  have hd := f.disjoint hA hB hne
  have hxy : x ∉ B := disjoint_left.mp hd hx
  have heTop : e ∉ g.cut (A ∪ B) := by
    rcases hcross with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [Graph.cut,ha,hb,hx,hy]
  have noTop (j : E) (hj : Enters g (insert e F) head' (A ∪ B) j) : False := by
    rcases mem_insert.mp hj.1 with hje|hjF
    · exact heTop (hje ▸ hj.2.1)
    · exact merge_no_cut hA hB (hf hjF) hj.2.1
  have old {S : Finset V} {j : E} (hj : Enters g (insert e F) head' S j)
      (hn : j ≠ e) : Enters g F head S j := by
    exact ⟨(mem_insert.mp hj.1).resolve_left hn,hj.2.1,by simpa [head',hn] using hj.2.2⟩
  have forced (S : Finset V) (hs : S ∈ f.fam) (hxS : x ∈ S)
      (j : E) (hj : Enters g (insert e F) head' S j) : j = e := by
    by_contra hn
    exact disjoint_left.mp (h.guard.clear S hs j (old hj hn)) hxS (mem_insert_self _ _)
  have old_ne {S : Finset V} {j : E} (hxS : x ∉ S)
      (hj : Enters g (insert e F) head' S j) : j ≠ e := by
    intro he
    subst j
    exact hxS (hxe ▸ hj.2.2)
  refine ⟨head',⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rcases hcross with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [ha,hb,hxW,hyW]
    · exact h.rooted.supp _ hj
  · intro S hSR v hvW hvS
    by_cases hxS : x ∈ S
    · by_cases hyS : y ∈ S
      · have d : Disjoint (S ∩ B) (insert x R) := by
          refine disjoint_left.mpr fun w hw hm => ?_
          rcases mem_insert.mp hm with rfl|hwR
          · exact hxy (mem_inter.mp hw).2
          · exact disjoint_left.mp hSR (mem_inter.mp hw).1 hwR
        obtain ⟨j,hj,hc⟩ := h.rooted.cut (S ∩ B) d y hyW (mem_inter.mpr ⟨hyS,hy⟩)
        refine ⟨j,mem_insert_of_mem hj,?_⟩
        have hno := f.no_old hB (hf hj)
        simp only [Graph.cut,mem_filter,mem_univ,true_and,mem_inter] at hc hno ⊢
        tauto
      · refine ⟨e,mem_insert_self _ _,?_⟩
        rcases hcross with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [Graph.cut,ha,hb,hxS,hyS]
    · have hSR' : Disjoint S (insert x R) := by
        refine disjoint_left.mpr fun w hw hm => ?_
        rcases mem_insert.mp hm with rfl|hwR
        · exact hxS hw
        · exact disjoint_left.mp hSR hw hwR
      obtain ⟨j,hj,hc⟩ := h.rooted.cut S hSR' v hvW hvS
      exact ⟨j,mem_insert_of_mem hj,hc⟩
  · intro j hj
    by_cases hn : j = e
    · subst j
      rw [hxe]
      exact hcross.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
    · simpa [head',hn] using h.guard.ends j ((mem_insert.mp hj).resolve_left hn)
  · intro S hs j l hj hl
    rcases mem_insert.mp hs with rfl|hs
    · exact (noTop j hj).elim
    · by_cases hxS : x ∈ S
      · exact (forced S hs hxS j hj).trans (forced S hs hxS l hl).symm
      · exact h.guard.unique S hs j l (old hj (old_ne hxS hj)) (old hl (old_ne hxS hl))
  · intro S hs j hj
    rcases mem_insert.mp hs with rfl|hs
    · exact (noTop j hj).elim
    · by_cases hje : j = e
      · subst j
        have hxS : x ∈ S := hxe ▸ hj.2.2
        exact hdis.mono_left (f.nested hs hA hxS hx)
      · exact (h.guard.clear S hs j (old hj hje)).mono_right (subset_insert _ _)

#print axioms attach_global
#print axioms guard_insert_region

end PCTSP.RuntimeScan
