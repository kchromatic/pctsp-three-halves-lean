module

public import PCTSP.Stages

@[expose] public section

/-! Initial partition, single-edge merger, and old tight edges. -/
namespace PCTSP.Growth.Forest
open Finset Scan
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
         {g : Graph V E} {Q : Finset V}

omit [Fintype E] in
theorem initial (g : Graph V E) (Q : Finset V) (hne : Q.Nonempty) :
    ∃ f : Forest g Q, f.D = ∅ := by
  let P := insert Q ((univ \ Q).image fun v => ({v} : Finset V))
  have mem (A) (h : A ∈ P) : A = Q ∨ ∃ v ∉ Q, A = ({v} : Finset V) := by
    rcases mem_insert.mp h with he|h
    · exact .inl he
    obtain ⟨v,hv,he⟩ := mem_image.mp h
    exact .inr ⟨v,(mem_sdiff.mp hv).2,he.symm⟩
  have hist : ∀ A ∈ P, History g Q A ∅ {A} := by
    intro A ha
    apply History.start
    rcases mem A ha with rfl|⟨v,_,rfl⟩
    · exact .inl (Subset.refl _)
    · simp
  have ne : ∀ A ∈ P, A.Nonempty := by
    intro A ha
    rcases mem A ha with h|⟨v,_,rfl⟩
    · exact h.symm ▸ hne
    · simp
  have cov (v : V) : ∃ A ∈ P, v ∈ A := by
    by_cases h : v ∈ Q
    · exact ⟨Q,mem_insert_self _ _,h⟩
    exact ⟨{v}, mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)),
      mem_singleton_self _⟩
  have uniq : ∀ A ∈ P, ∀ B ∈ P, ∀ v ∈ A, v ∈ B → A = B := by
    intro A ha B hb v hva hvb
    rcases mem A ha with rfl|⟨u,hu,rfl⟩ <;> rcases mem B hb with h|⟨w,hw,h⟩ <;>
      subst_vars <;> simp_all
  let f : Forest g Q := ⟨P, fun _ => ∅, fun A => {A},hist,ne,cov,uniq,
    ⟨Q,mem_insert_self _ _,Subset.refl _⟩⟩
  exact ⟨f,by ext e; simp [D,f]⟩

variable (f : Forest g Q)

omit [Fintype V] in
/-- A current crossing cannot already be recorded. -/
theorem no_old {A : Finset V} (ha : A ∈ f.P) {e : E} (he : e ∈ f.D) :
    e ∉ g.cut A := by
  obtain ⟨B,hb,he⟩ := mem_biUnion.mp he
  obtain ⟨hu,hv⟩ := (f.hist B hb).ends _ he
  intro hc
  rcases (mem_filter.mp hc).2 with ⟨h,h'⟩|⟨h,h'⟩
  · exact h' ((f.unique B hb A ha _ hu h) ▸ hv)
  · exact h' ((f.unique B hb A ha _ hv h) ▸ hu)

omit [Fintype V] in
theorem merge {e : E} (cross : ∃ A ∈ f.P, e ∈ g.cut A) :
    ∃ z : Forest g Q, z.P.card < f.P.card ∧ f.fam ⊆ z.fam ∧ z.D ⊆ insert e f.D := by
  obtain ⟨A,ha,hu⟩ := f.cover (g.a e)
  obtain ⟨B,hb,hv⟩ := f.cover (g.b e)
  have hn : A ≠ B := by
    rintro rfl
    obtain ⟨C,hc,he⟩ := cross
    rcases (mem_filter.mp he).2 with ⟨h,h'⟩|⟨h,h'⟩
    · exact h' ((f.unique A ha C hc _ hu h) ▸ hv)
    · exact h' ((f.unique A ha C hc _ hv h) ▸ hu)
  let U := A ∪ B
  let rest := (f.P.erase A).erase B
  let P := insert U rest
  let Dof := fun C => if C = U then insert e (f.Dof A ∪ f.Dof B) else f.Dof C
  let famOf := fun C => if C = U then insert U (f.famOf A ∪ f.famOf B) else f.famOf C
  have old {C} (h : C ∈ rest) : C ∈ f.P := (mem_erase.mp (mem_erase.mp h).2).2
  have apart {C} (h : C ∈ rest) : Disjoint C U :=
    disjoint_union_right.mpr ⟨f.disjoint (old h) ha (mem_erase.mp (mem_erase.mp h).2).1,
      f.disjoint (old h) hb (mem_erase.mp h).1⟩
  have hU : U ∉ rest := by
    intro h
    have hm : g.a e ∈ U := mem_union_left _ hu
    exact disjoint_left.mp (apart h) hm hm
  have hist : ∀ C ∈ P, History g Q C (Dof C) (famOf C) := by
    intro C hc
    rcases mem_insert.mp hc with rfl|h
    · simp only [Dof, famOf, ite_true]
      exact History.merge (f.hist A ha) (f.hist B hb) (f.disjoint ha hb hn) e (.inl ⟨hu,hv⟩)
    · have hne : C ≠ U := fun h' => hU (h' ▸ h)
      simp only [Dof, famOf, ite_eq_right hne]
      exact f.hist _ (old h)
  have ne : ∀ C ∈ P, C.Nonempty := by
    intro C hc
    rcases mem_insert.mp hc with rfl|h
    · exact ⟨g.a e,mem_union_left _ hu⟩
    exact f.nonempty _ (old h)
  have map (C) (h : C ∈ f.P) :
      ∃ S ∈ P, C ⊆ S ∧ f.famOf C ⊆ famOf S := by
    by_cases hca : C = A
    · subst C
      refine ⟨U, mem_insert_self _ _, subset_union_left, ?_⟩
      simp only [famOf, ite_true]
      exact Subset.trans subset_union_left (subset_insert _ _)
    by_cases hcb : C = B
    · subst C
      refine ⟨U, mem_insert_self _ _, subset_union_right, ?_⟩
      simp only [famOf, ite_true]
      exact Subset.trans subset_union_right (subset_insert _ _)
    have hrest := mem_erase.mpr ⟨hcb,mem_erase.mpr ⟨hca,h⟩⟩
    have hne : C ≠ U := fun h' => hU (h' ▸ hrest)
    exact ⟨C, mem_insert_of_mem hrest, Subset.refl _, by simp [famOf,hne]⟩
  have cov (v : V) : ∃ C ∈ P, v ∈ C := by
    obtain ⟨C,hc,h⟩ := f.cover v
    obtain ⟨S,hs,hsub,_⟩ := map _ hc
    exact ⟨S,hs,hsub h⟩
  have uniq : ∀ C ∈ P, ∀ S ∈ P, ∀ v ∈ C, v ∈ S → C = S := by
    intro C hc S hs v h1 h2
    rcases mem_insert.mp hc with rfl|h <;> rcases mem_insert.mp hs with rfl|k
    · rfl
    · exact (disjoint_left.mp (apart k) h2 h1).elim
    · exact (disjoint_left.mp (apart h) h1 h2).elim
    · exact f.unique C (old h) S (old k) _ h1 h2
  obtain ⟨C,hc,hq⟩ := f.base
  obtain ⟨S,hs,hsub,_⟩ := map _ hc
  let z : Forest g Q := ⟨P,Dof,famOf,hist,ne,cov,uniq,⟨S,hs,Subset.trans hq hsub⟩⟩
  refine ⟨z,?_,?_,?_⟩
  · change (insert U rest).card < _
    rw [card_insert_of_notMem hU]
    have h1 := card_erase_add_one ha
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hn.symm,hb⟩)
    unfold rest
    omega
  · intro X hX
    obtain ⟨Y,hy,hxy⟩ := mem_biUnion.mp hX
    obtain ⟨Z,hz,_,hyz⟩ := map _ hy
    exact mem_biUnion.mpr ⟨Z,hz,hyz hxy⟩
  · intro i hi
    change i ∈ P.biUnion Dof at hi
    obtain ⟨Y,hy,hiy⟩ := mem_biUnion.mp hi
    rcases mem_insert.mp hy with rfl|h
    · simp only [Dof, ite_true, mem_insert, mem_union] at hiy
      exact mem_insert.mpr (hiy.imp_right (fun k => k.elim
        (fun k => mem_biUnion.mpr ⟨A,ha,k⟩) (fun k => mem_biUnion.mpr ⟨B,hb,k⟩)))
    · have hne : Y ≠ U := fun h' => hU (h' ▸ h)
      simp only [Dof, ite_eq_right hne] at hiy
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨Y,old h,hiy⟩)

end PCTSP.Growth.Forest
