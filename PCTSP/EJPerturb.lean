module

public import PCTSP.EJBasic

@[expose] public section

/-! A rational step to the first newly tight constraint. -/
namespace PCTSP.EJ
open Finset Model

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {g : Graph V E} {T : Finset V} {z d : E → ℚ}

noncomputable def slackCount (g : Graph V E) (T : Finset V) (z : E → ℚ) : ℕ := by
  classical
  exact #{e | 0 < z e} + #{S : Finset V | oddCut T S ∧ 1 < mass z (g.cut S)}

theorem perturb (hz : Feas g T z) (hs : ∀ e, z e = 0 → d e = 0)
    (ht : ∀ S, oddCut T S → mass z (g.cut S) = 1 → mass d (g.cut S) = 0)
    (hneg : ∃ e, d e < 0) :
    ∃ δ : ℚ, 0 < δ ∧ Feas g T (fun e => z e + δ * d e) ∧
      slackCount g T (fun e => z e + δ * d e) < slackCount g T z := by
  classical
  let A := univ.filter (fun e => d e < 0)
  let B := univ.filter (fun S : Finset V => oddCut T S ∧ mass d (g.cut S) < 0)
  let a := fun e => z e / (-d e)
  let b := fun S => (mass z (g.cut S) - 1) / (-mass d (g.cut S))
  let C := A.image a ∪ B.image b
  have ea : ∀ e ∈ A, 0 < z e := by
    intro e he
    exact (hz.1 e).lt_of_ne (fun h => (mem_filter.mp he).2.ne (hs e h.symm))
  have eb : ∀ S ∈ B, 1 < mass z (g.cut S) := by
    intro S h
    obtain ⟨ho,hd⟩ := (mem_filter.mp h).2
    exact (hz.2 S ho).lt_of_ne (fun h' => hd.ne (ht S ho h'.symm))
  have hC : C.Nonempty := by
    obtain ⟨e,he⟩ := hneg
    exact ⟨a e,mem_union.mpr (.inl (mem_image.mpr
      ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩))⟩
  let δ := C.min' hC
  have hδ : δ ∈ C := min'_mem C hC
  have hpos : 0 < δ := by
    rcases mem_union.mp hδ with h|h
    · obtain ⟨e,he,he'⟩ := mem_image.mp h
      rw [← he']
      exact div_pos (ea e he) (neg_pos.mpr (mem_filter.mp he).2)
    · obtain ⟨S,hS,hS'⟩ := mem_image.mp h
      rw [← hS']
      exact div_pos (sub_pos.mpr (eb S hS)) (neg_pos.mpr (mem_filter.mp hS).2.2)
  let w := fun e => z e + δ * d e
  have hm : ∀ H, mass w H = mass z H + δ * mass d H := by
    intro H
    simp [mass,w,sum_add_distrib,mul_sum]
  have hw : Feas g T w := by
    constructor
    · intro e
      by_cases h : d e < 0
      · have he : a e ∈ C := mem_union.mpr (.inl (mem_image.mpr
          ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
        have hle : δ * -d e ≤ z e := (le_div_iff₀ (neg_pos.mpr h)).mp (min'_le _ _ he)
        unfold w
        linarith
      · exact add_nonneg (hz.1 e) (mul_nonneg hpos.le (le_of_not_gt h))
    · intro S ho
      rw [hm]
      by_cases h : mass d (g.cut S) < 0
      · have he : b S ∈ C := mem_union.mpr (.inr (mem_image.mpr
          ⟨S,mem_filter.mpr ⟨mem_univ _,ho,h⟩,rfl⟩))
        have hle : δ * -mass d (g.cut S) ≤ mass z (g.cut S) - 1 :=
          (le_div_iff₀ (neg_pos.mpr h)).mp (min'_le _ _ he)
        linarith
      · exact le_add_of_le_of_nonneg (hz.2 S ho) (mul_nonneg hpos.le (le_of_not_gt h))
  let P := fun u : E → ℚ => univ.filter (fun e => 0 < u e)
  let Q := fun u : E → ℚ => univ.filter
    (fun S : Finset V => oddCut T S ∧ 1 < mass u (g.cut S))
  have hP : P w ⊆ P z := by
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,(hz.1 e).lt_of_ne ?_⟩
    intro he'
    have h := (mem_filter.mp he).2
    simp [w,hs e he'.symm,he'.symm] at h
  have hQ : Q w ⊆ Q z := by
    intro S hS
    obtain ⟨ho,h⟩ := (mem_filter.mp hS).2
    refine mem_filter.mpr ⟨mem_univ _,ho,(hz.2 S ho).lt_of_ne ?_⟩
    intro h'
    simp [hm,ht S ho h'.symm,h'.symm] at h
  refine ⟨δ,hpos,hw,?_⟩
  change (P w).card + (Q w).card < (P z).card + (Q z).card
  rcases mem_union.mp hδ with h|h
  · obtain ⟨e,he,h'⟩ := mem_image.mp h
    have hh := (div_eq_iff (neg_pos.mpr (mem_filter.mp he).2).ne').mp h'
    apply Nat.add_lt_add_of_lt_of_le _ (card_le_card hQ)
    apply card_lt_card
    refine (ssubset_iff_of_subset hP).mpr
      ⟨e,mem_filter.mpr ⟨mem_univ _,ea e he⟩,fun h => ?_⟩
    have hl := (mem_filter.mp h).2
    unfold w at hl
    linarith
  · obtain ⟨S,hS,h'⟩ := mem_image.mp h
    have hh := (div_eq_iff (neg_pos.mpr (mem_filter.mp hS).2.2).ne').mp h'
    apply Nat.add_lt_add_of_le_of_lt (card_le_card hP)
    apply card_lt_card
    refine (ssubset_iff_of_subset hQ).mpr
      ⟨S,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hS).2.1,eb S hS⟩,fun h => ?_⟩
    have hl := (mem_filter.mp h).2.2
    rw [hm] at hl
    linarith

end PCTSP.EJ
