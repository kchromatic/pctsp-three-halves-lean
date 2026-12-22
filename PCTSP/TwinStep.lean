module

public import PCTSP.Interpolation
public import PCTSP.Contraction
public import PCTSP.Lift
public import PCTSP.EJBasic

@[expose] public section

/-! Simultaneous contraction, one-passage lifting and the active set.
Vertices of the contracted graph are labelled by finite sets. Edge labels
are retained; an edge internal to a block simply becomes a loop. -/
namespace PCTSP.TwinStep
open Finset Model Interpolation
open Contraction (Blocks block Uncovered Outside FreeInterior)
variable {V E : Type} [DecidableEq V]
    {T A C : Finset V} {U B H : Finset (Finset V)} {J : Finset E}

def contract (g : Graph V E) (B : Finset (Finset V)) : Graph (Finset V) E :=
  ⟨block B ∘ g.a, block B ∘ g.b⟩

def tags (T : Finset V) := T.image fun v => ({v} : Finset V)

lemma fixed (h : Uncovered B v) : block B v = {v} := by
  have he : B.filter (fun C => v ∈ C) = ∅ := by
    ext C
    simp
    exact h C
  simp [block,he]

lemma exact_block (hB : Blocks B) (ha : A ∈ B) (hv : v ∈ A) :
    block B v = A := by
  apply Subset.antisymm
  · intro w hw
    rcases mem_insert.mp hw with hh|hh
    · exact hh.symm ▸ hv
    obtain ⟨C,hC,hwc⟩ := mem_biUnion.mp hh
    obtain ⟨hc,hv'⟩ := mem_filter.mp hC
    by_cases h : C = A
    · subst C; exact hwc
    exact (disjoint_left.mp (hB A ha C hc h) hv hv').elim
  · intro w hw
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨ha,hv⟩,hw⟩)

lemma tags_disjoint (ht : ∀ A ∈ B, Disjoint T A) : Disjoint (tags T) B := by
  apply disjoint_left.mpr
  intro X hx hB
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact disjoint_left.mp (ht _ hB) hv (mem_singleton_self _)

variable [Fintype V] [Fintype E] {g : Graph V E} {l z : E → ℚ} {w : Finset V → ℚ}

def pull (B R : Finset (Finset V)) := univ.filter fun v => block B v ∈ R

lemma pull_block (hB : Blocks B) (ha : A ∈ B) : pull B {A} = A := by
  ext v
  simp only [pull,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · intro h
    exact h ▸ (show v ∈ block B v from mem_insert_self _ _)
  · exact exact_block hB ha

lemma pull_fixed (h : Uncovered B v) : pull B {{v}} = {v} := by
  ext u
  simp only [pull,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · intro he
    exact mem_singleton.mp (show u ∈ ({v} : Finset V) by rw [← he]; exact mem_insert_self _ _)
  · rintro rfl; exact fixed h

lemma pull_count (ht : ∀ A ∈ B, Disjoint T A) (R : Finset (Finset V)) :
    (tags T ∩ R).card = (T ∩ pull B R).card := by
  have he : tags T ∩ R = tags (T ∩ pull B R) := by
    ext A
    simp only [tags,mem_inter,mem_image,pull,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,h⟩
      have hh := fixed (show Uncovered B v from fun C hc => disjoint_left.mp (ht _ hc) hv)
      exact ⟨v,⟨hv,hh.symm ▸ h⟩,rfl⟩
    · rintro ⟨v,⟨hv,h⟩,rfl⟩
      have hh := fixed (show Uncovered B v from fun C hc => disjoint_left.mp (ht _ hc) hv)
      exact ⟨⟨v,hv,rfl⟩,hh ▸ h⟩
  rw [he,tags,card_image_of_injective]
  exact fun _ _ h => singleton_injective h

lemma pull_cut (g : Graph V E) (B R : Finset (Finset V)) :
    (contract g B).cut R = g.cut (pull B R) := by
  ext e
  have hl : e ∈ (contract g B).cut R ↔
      (block B (g.a e) ∈ R ∧ block B (g.b e) ∉ R) ∨ (block B (g.b e) ∈ R ∧ block B (g.a e) ∉ R) :=
    Finset.mem_filter_univ _
  have hr : e ∈ g.cut (pull B R) ↔
      (g.a e ∈ pull B R ∧ g.b e ∉ pull B R) ∨ (g.b e ∈ pull B R ∧ g.a e ∉ pull B R) :=
    Finset.mem_filter_univ _
  rw [hl,hr]
  simp [pull]

lemma pull_feas (ht : ∀ A ∈ B, Disjoint T A) (hz : EJ.Feas g T z) :
    EJ.Feas (contract g B) (tags T) z := by
  refine ⟨hz.1,fun S h => ?_⟩
  rw [pull_cut]
  apply hz.2
  rwa [oddCut,pull_count ht] at h

variable [DecidableEq E]

lemma restore (hB : Blocks B) (hsub : B ⊆ U)
    (ht : ∀ A ∈ U, Disjoint T A) (hc : ∀ e, 0 ≤ l e)
    (lift : Contraction.Lift g U l)
    (hj : Join (contract g B) (tags T) J)
    (bound : ∀ A ∈ B, (J ∩ (contract g B).cut {A}).card ≤ 2) :
    ∃ G, Join g T G ∧ cost l (ind G) ≤ cost l (ind J) ∧
      ∀ A ∈ B, ∀ C ∈ U, C ⊆ A → mass (ind G) (g.cut C) ≤ 2 := by
  have htB := fun A ha => ht A (hsub ha)
  have parity (S : Finset (Finset V)) :
      Contraction.n g J (pull B S) % 2 = (T ∩ pull B S).card % 2 := by
    have hh := hj S
    rwa [pull_cut,pull_count htB] at hh
  have he : ∀ A ∈ B, Contraction.n g J A % 2 = 0 := by
    intro A ha
    have hh := parity {A}
    rwa [pull_block hB ha,disjoint_iff_inter_eq_empty.mp (htB A ha),card_empty] at hh
  have ho : ∀ v, Uncovered B v → Contraction.n g J {v} % 2 = (T ∩ {v}).card % 2 := by
    intro v hv
    have hh := parity {{v}}
    rwa [pull_fixed hv] at hh
  obtain ⟨G,hG,h',_,hs⟩ := Contraction.lift_blocks lift hc ht hB hsub he ho
  refine ⟨G,hG,?_,?_⟩
  · rw [cost_ind,cost_ind]
    exact h'
  · intro A ha C hC hca
    have hb := bound A ha
    rw [pull_cut,pull_block hB ha] at hb
    rw [mass_ind]
    exact_mod_cast (show (G ∩ g.cut C).card ≤ 2 from hs A ha hb C hC hca)


/-- The maximal low blocks. -/
def tops (L : Finset (Finset V)) := L.filter fun A => ∀ C ∈ L, A ⊆ C → C = A

lemma covered (h : C ∈ U) : ∃ A ∈ tops U, C ⊆ A := by
  let L := U.filter (C ⊆ ·)
  obtain ⟨A,hA,hmax⟩ := L.exists_max_image Finset.card ⟨C,mem_filter.mpr ⟨h,Subset.refl _⟩⟩
  have ⟨ha,hca⟩ := mem_filter.mp hA
  refine ⟨A,mem_filter.mpr ⟨ha,?_⟩,hca⟩
  intro X hx hax
  exact (eq_of_subset_of_card_le hax (hmax X (mem_filter.mpr ⟨hx,hca.trans hax⟩))).symm

lemma tops_disjoint (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C) :
    Blocks (tops U) := by
  intro A hA C hC hn
  obtain ⟨ha,ham⟩ := mem_filter.mp hA
  obtain ⟨hc,hcm⟩ := mem_filter.mp hC
  exact ((lam A ha C hc).resolve_left (fun f => hn (ham C hc f))).resolve_left
    (fun f => hn (hcm A ha f).symm)

omit [Fintype V] in
lemma tariff_nonneg (hs : H ⊆ U) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (e : E) : 0 ≤ tariff g l H w e := by
  refine add_nonneg (hl e) (sum_nonneg (fun C h => ?_))
  split
  · exact hw _ (hs h)
  · exact le_rfl

omit [Fintype V] in
lemma tariff_free (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hf : FreeInterior g U l) (hB : B ⊆ U)
    (hs : H ⊆ U) (hh : ∀ D ∈ H, ∀ A ∈ B, ¬ D ⊆ A)
    (cover : ∀ C ∈ U \ H, ∃ A ∈ B, C ⊆ A) :
    FreeInterior g (U \ H) (tariff g l H w) := by
  intro C hc S hs' hn
  obtain ⟨A,ha,hca⟩ := cover C hc
  obtain ⟨e,he,h1,h2,h3⟩ := hf C (mem_sdiff.mp hc).1 S hs' hn
  refine ⟨e,he,h1,h2,?_⟩
  rw [tariff,h3,zero_add]
  apply sum_eq_zero
  intro D hd
  apply ite_eq_right
  intro hcross
  have hh1 := hca h1
  have hh2 := hca h2
  rcases (lam D (hs hd) A (hB ha)).resolve_left (hh D hd A ha) with h|h
  · exact (Contraction.mem_cut.mp hcross).elim (fun k => k.2 (h hh2)) (fun k => k.2 (h hh1))
  · exact (Contraction.mem_cut.mp hcross).elim (fun k => disjoint_left.mp h k.1 hh1)
      (fun k => disjoint_left.mp h k.1 hh2)

end PCTSP.TwinStep
