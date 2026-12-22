module

public import PCTSP.RuntimeGrowthTapeSpecV9

@[expose] public section

namespace PCTSP.RuntimeGrowthTape
open Finset Growth WTAP.Frontier.Flow PCTSP.RuntimeGraphOps
open ExecutableGrowthV8
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option quotPrecheck false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}

section MergeShape
variable (u : ExecutableGrowthV8.State g Q flag c β) (e : E)
variable (cross : ∃ A ∈ u.run.f.P, e ∈ g.cut A) (tight : c e = u.run.p.load g e)
local notation "A" => u.forest.owner (g.a e)
local notation "B" => u.forest.owner (g.b e)
local notation "U" => A ∪ B
local notation "P" => u.run.f.P
local notation "rest" => ((u.run.f.P.erase A).erase B)
local notation "z" => (u.merge cross tight).val

theorem merge_owner_mem : A ∈ P ∧ B ∈ P := by
  rw [u.same]
  exact ⟨u.forest.owner_mem _,u.forest.owner_mem _⟩

include cross in
theorem merge_distinct : A ≠ B := by
  obtain ⟨ha,hb⟩ := merge_owner_mem u e
  have hu := u.forest.owner_in (g.a e)
  have hv := u.forest.owner_in (g.b e)
  intro hab
  have hvA : g.b e ∈ A := hab.symm ▸ hv
  obtain ⟨C,hc,he⟩ := cross
  rcases (mem_filter.mp he).2 with ⟨h,h'⟩|⟨h,h'⟩
  · exact h' ((u.run.f.unique A ha C hc _ hu h) ▸ hvA)
  · exact h' ((u.run.f.unique A ha C hc _ hvA h) ▸ hu)

include cross in
theorem merge_fresh : U ∉ u.run.f.fam := by
  intro h
  obtain ⟨ha,hb⟩ := merge_owner_mem u e
  have hu := u.forest.owner_in (g.a e)
  have hv := u.forest.owner_in (g.b e)
  have hh : U ⊆ A := u.run.f.nested h ha (mem_union_left _ hu) hu
  exact disjoint_left.mp (u.run.f.disjoint ha hb (merge_distinct u e cross))
    (hh (mem_union_right _ hv)) hv

theorem merge_P : (z).run.f.P = insert U rest := by
  change insert U ((u.forest.f.P.erase A).erase B) = insert U rest
  rw [u.same]

theorem merge_owner (a : V) :
    (z).forest.owner a = if u.forest.owner a = A ∨ u.forest.owner a = B then U
      else u.forest.owner a := rfl

/-- A chronological union contributes exactly the old contents and one
new item, with both child records folded into their merged parent. -/
private theorem biUnion_merge {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (parts : Finset X) (a b union : X) (new : Y) (f : X → Finset Y)
    (ha : a ∈ parts) (hb : b ∈ parts) (hn : union ∉ (parts.erase a).erase b) :
    (insert union ((parts.erase a).erase b)).biUnion
      (fun C => if C = union then insert new (f a ∪ f b) else f C)
      = insert new (parts.biUnion f) := by
  ext x
  constructor
  · intro hx
    obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hx
    rcases mem_insert.mp hC with rfl|hC
    · simp only [ite_true,mem_insert,mem_union] at hx
      rcases hx with rfl|hx|hx
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨a,ha,hx⟩)
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨b,hb,hx⟩)
    · have hne : C ≠ union := fun h => hn (h ▸ hC)
      rw [ite_eq_right hne] at hx
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨C,(mem_erase.mp (mem_erase.mp hC).2).2,hx⟩)
  · intro hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_biUnion.mpr ⟨union,mem_insert_self _ _,by simp⟩
    obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hx
    by_cases hca : C = a
    · subst C
      exact mem_biUnion.mpr ⟨union,mem_insert_self _ _,by simp [hx]⟩
    by_cases hcb : C = b
    · subst C
      exact mem_biUnion.mpr ⟨union,mem_insert_self _ _,by simp [hx]⟩
    have hr : C ∈ (parts.erase a).erase b := mem_erase.mpr ⟨hcb,mem_erase.mpr ⟨hca,hC⟩⟩
    have hne : C ≠ union := fun h => hn (h ▸ hr)
    exact mem_biUnion.mpr ⟨C,mem_insert_of_mem hr,by simp [hne,hx]⟩

theorem merge_fam : (z).run.f.fam = insert U u.run.f.fam := by
  obtain ⟨ha,hb⟩ := merge_owner_mem u e
  have hu : U ∉ rest := fun h => merge_fresh u e cross
    (u.run.f.top (mem_erase.mp (mem_erase.mp h).2).2)
  rw [u.same] at ha hb hu
  change (insert U ((u.forest.f.P.erase A).erase B)).biUnion
    (fun C => if C = U then insert U (u.forest.f.famOf A ∪ u.forest.f.famOf B) else u.forest.f.famOf C)
      = insert U u.run.f.fam
  rw [u.same]
  exact biUnion_merge _ _ _ _ _ _ ha hb hu

theorem merge_D : (z).run.f.D = insert e u.run.f.D := by
  obtain ⟨ha,hb⟩ := merge_owner_mem u e
  have hu : U ∉ rest := fun h => merge_fresh u e cross
    (u.run.f.top (mem_erase.mp (mem_erase.mp h).2).2)
  rw [u.same] at ha hb hu
  change (insert U ((u.forest.f.P.erase A).erase B)).biUnion
    (fun C => if C = U then insert e (u.forest.f.Dof A ∪ u.forest.f.Dof B) else u.forest.f.Dof C)
      = insert e u.run.f.D
  rw [u.same]
  exact biUnion_merge _ _ _ _ _ _ ha hb hu

include cross in
theorem merge_edge_fresh : e ∉ u.run.f.D := by
  intro he
  obtain ⟨C,hC,he⟩ := mem_biUnion.mp he
  obtain ⟨ha,hb⟩ := (u.run.f.hist C hC).ends e he
  obtain ⟨ha',hb'⟩ := merge_owner_mem u e
  have heA := u.run.f.unique C hC A ha' (g.a e) ha (u.forest.owner_in _)
  have heB := u.run.f.unique C hC B hb' (g.b e) hb (u.forest.owner_in _)
  exact merge_distinct u e cross (heA.symm.trans heB)

end MergeShape

end PCTSP.RuntimeGrowthTape
