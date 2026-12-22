module

public import PCTSP.EJBasic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Convexity and upward closure of the finite join dominant. -/
namespace PCTSP.EJ
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
  {g : Graph V E} {T : Finset V} {z z₁ z₂ : E → ℚ}

theorem mono (hz : ∀ e, z₁ e ≤ z e) (h1 : Dist g T z₁) : Dist g T z := by
  obtain ⟨I,ht,p,J,hp,hs,hj,he⟩ := h1
  exact ⟨I,ht,p,J,hp,hs,hj,fun e => (he e).trans (hz e)⟩

theorem mix {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = 1)
    (hz : ∀ e, a * z₁ e + b * z₂ e ≤ z e)
    (h1 : Dist g T z₁) (h2 : Dist g T z₂) : Dist g T z := by
  obtain ⟨I,ht,p,J,hp,hps,hj,he⟩ := h1
  obtain ⟨K,hu,q,L,hq,hqs,hl,hf⟩ := h2
  refine ⟨I ⊕ K, inferInstance, Sum.elim (fun i => a * p i) (fun k => b * q k),
    Sum.elim J L, ?_, ?_, ?_, ?_⟩
  · rintro (i|k)
    · exact mul_nonneg ha.le (hp i)
    · exact mul_nonneg hb.le (hq k)
  · rw [Fintype.sum_sum_type]
    simp [← mul_sum,hps,hqs,hs]
  · rintro (i|k) h
    · exact hj i (pos_of_mul_pos_right h ha.le)
    · exact hl k (pos_of_mul_pos_right h hb.le)
  · intro e
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left (he e) ha.le)
      (mul_le_mul_of_nonneg_left (hf e) hb.le)).trans (hz e)

end PCTSP.EJ

