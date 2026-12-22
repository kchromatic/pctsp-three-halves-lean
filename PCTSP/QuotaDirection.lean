module

public import PCTSP.Quota
public import PCTSP.TwinRound

@[expose] public section

/-! Geometric part of the variable-quota rounding reduction.
The remaining input is the arbitrary even-cap version of the twin gadget. -/
namespace PCTSP.Quota
open Finset Model Interpolation TwinStep
open Contraction (Blocks block Uncovered Outside FreeInterior)
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {T A C : Finset V} {U B H : Finset (Finset V)} {J : Finset E}
    {g : Graph V E} {l z : E → ℚ} {w : Finset V → ℚ} {q : Finset V → ℕ}

lemma restore_general (hB : Blocks B) (hsub : B ⊆ U)
    (ht : ∀ A ∈ U, Disjoint T A) (hc : ∀ e, 0 ≤ l e)
    (lift : Contraction.GeneralLift g U l)
    (hj : Join (contract g B) (tags T) J)
    (bound : ∀ A ∈ B, (J ∩ (contract g B).cut {A}).card ≤ q A)
    (mono : ∀ A ∈ B, ∀ C ∈ U, C ⊆ A → q A ≤ q C) :
    ∃ G, Join g T G ∧ cost l (ind G) ≤ cost l (ind J) ∧
      ∀ A ∈ B, ∀ C ∈ U, C ⊆ A → mass (ind G) (g.cut C) ≤ q C := by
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
  obtain ⟨G,hG,h',_,hs⟩ := Contraction.general_lift_blocks lift hc ht hB hsub he ho
  refine ⟨G,hG,?_,?_⟩
  · rw [cost_ind,cost_ind]
    exact h'
  · intro A ha C hC hca
    have hb := bound A ha
    rw [pull_cut,pull_block hB ha] at hb
    rw [mass_ind]
    exact_mod_cast (show (G ∩ g.cut C).card ≤ q C from (hs A ha C hC hca).trans (hb.trans (mono A ha C hC hca)))


variable (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)

include lam ht hf hl hw in
theorem direction_exists_general (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → q A ≤ q C)
    (capSolver : ∀ (G : Graph (Finset V) E) (T R : Finset (Finset V)) (x c : E → ℚ),
      R ⊆ U → EJ.Feas G T x → (∀ v ∈ R, mass x (G.cut {v}) ≤ q v) → Disjoint T R →
      (∀ e, 0 ≤ c e) → ∃ J, Join G T J ∧ cost c (ind J) ≤ cost c x ∧
        ∀ v ∈ R, (J ∩ G.cut {v}).card ≤ q v)
    (hz : admissible g T z) :
    ∃ H J, Quota.direction g T l U H w (fun C => q C) z J := by
  let L := Quota.low g U (fun C => q C) z
  let B := tops L
  let H := U.filter fun C => ¬ ∃ A ∈ B, C ⊆ A
  let b := tariff g l H w
  have lu : L ⊆ U := filter_subset _ _
  have bl : B ⊆ L := filter_subset _ _
  have bu := bl.trans lu
  have hu : H ⊆ U := filter_subset _ _
  have hh : ∀ D ∈ H, ∀ A ∈ B, ¬ D ⊆ A :=
    fun D hD A hA h => (mem_filter.mp hD).2 ⟨A,hA,h⟩
  have cover : ∀ C ∈ U \ H, ∃ A ∈ B, C ⊆ A := by
    intro C hc
    obtain ⟨a,n⟩ := mem_sdiff.mp hc
    by_contra hn
    exact n (mem_filter.mpr ⟨a,hn⟩)
  have bu' : B ⊆ U \ H := fun A ha =>
    mem_sdiff.mpr ⟨bu ha,fun h => hh A h A ha (Subset.refl _)⟩
  have hB : Blocks B := tops_disjoint (fun A hA C hC => lam A (lu hA) C (lu hC))
  have bt : ∀ A ∈ B, Disjoint T A := fun A h => ht _ (bu h)
  have hb : ∀ e, 0 ≤ b e := tariff_nonneg hu hl hw
  have hz' : EJ.Feas g T z := ⟨fun e => (hz.1 e).1,hz.2⟩
  have cap : ∀ A ∈ B, mass z ((contract g B).cut {A}) ≤ q A := by
    intro A ha
    rw [pull_cut,pull_block hB ha]
    exact (mem_filter.mp (bl ha)).2
  obtain ⟨Q,hQ,hcost,hdeg⟩ := capSolver (contract g B) (tags T) B z b bu (pull_feas bt hz') cap (tags_disjoint bt) hb
  have free : FreeInterior g (U \ H) b := tariff_free lam hf bu hu hh cover
  have lift := Contraction.general_lift_of_free
    (fun A hA C hC => lam A (mem_sdiff.mp hA).1 C (mem_sdiff.mp hC).1) free
  obtain ⟨G,hG,hG',hinside⟩ := restore_general hB bu'
    (fun A ha => ht A (mem_sdiff.mp ha).1) hb lift hQ hdeg (fun A ha C hc hCA => mono A (bu ha) C (mem_sdiff.mp hc).1 hCA)
  refine ⟨H,G,hG,hu,?_,?_,hG'.trans hcost⟩
  · intro C hc
    exact lt_of_not_ge fun h => (mem_filter.mp hc).2 (covered (U := L)
      (mem_filter.mpr ⟨hu hc,h⟩))
  · intro C hc hn
    have hu' := mem_sdiff.mpr ⟨hc,hn⟩
    obtain ⟨A,hA,hCA⟩ := cover C hu'
    exact hinside A hA C hu' hCA

include lam ht hf hl hw in
/-- Variable-quota rounding conditional only on the even-cap solver. -/
theorem rounding_general
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → q A ≤ q C)
    (capSolver : ∀ (G : Graph (Finset V) E) (T R : Finset (Finset V)) (x c : E → ℚ),
      R ⊆ U → EJ.Feas G T x → (∀ v ∈ R, mass x (G.cut {v}) ≤ q v) → Disjoint T R →
      (∀ e, 0 ≤ c e) → ∃ J, Join G T J ∧ cost c (ind J) ≤ cost c x ∧
        ∀ v ∈ R, (J ∩ G.cut {v}).card ≤ q v)
    (hz : EJ.Feas g T z) :
    ∃ n J, Quota.Execution g T l U w (fun C => q C) (clip z) n J ∧ Join g T J ∧
        Quota.energy g l U w (fun C => q C) (ind J) ≤
          Quota.energy g l U w (fun C => q C) z ∧ n ≤ U.card + 1 := by
  obtain ⟨n,J,ex,hj,hc,hn⟩ := Quota.round hw
    (fun u hu => direction_exists_general lam ht hf hl hw mono capSolver hu)
    (clip_admissible hz)
  have he : Quota.energy g l U w (fun C => q C) (clip z) ≤
      Quota.energy g l U w (fun C => q C) z := by
    apply add_le_add
    · exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hl e)
    · apply sum_le_sum
      intro C hc
      apply mul_le_mul_of_nonneg_left _ (hw C hc)
      exact max_le_max (sub_le_sub (sum_le_sum (fun _ _ => min_le_left _ _)) le_rfl) le_rfl
  exact ⟨n,J,ex,hj,hc.trans he,hn⟩

end PCTSP.Quota
