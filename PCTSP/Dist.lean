module

public import PCTSP.EJBasic

@[expose] public section

namespace PCTSP.EJ
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {T : Finset V}

theorem dist_domination (h : ∀ z, Feas g T z → Dist g T z) : JoinDomination g T := by
  intro z hz ho l hl
  obtain ⟨I,fi,p,J,hp,ht,hj,he⟩ := h z ⟨hz,ho⟩
  letI : Fintype I := fi
  have hc : ∑ i, p i * cost l (ind (J i)) ≤ cost l z := by
    unfold cost
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro e _
    have h' := mul_le_mul_of_nonneg_left (he e) (hl e)
    rw [mul_sum] at h'
    simpa only [mul_left_comm] using h'
  by_contra hn
  have lt (i) (hi : 0 < p i) : cost l z < cost l (ind (J i)) :=
    lt_of_not_ge (fun hh => hn ⟨⟨J i,hj i hi⟩,hh⟩)
  obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, p i ≠ 0 by rw [ht]; norm_num)
  have hi'' := lt_of_le_of_ne (hp i) (Ne.symm hi')
  have hs : ∑ i, p i * cost l z < ∑ i, p i * cost l (ind (J i)) := by
    apply sum_lt_sum
    · intro a _
      rcases (hp a).eq_or_lt with h0|h1
      · simp [← h0]
      · exact (mul_lt_mul_of_pos_left (lt a h1) h1).le
    · exact ⟨i,hi,mul_lt_mul_of_pos_left (lt i hi'') hi''⟩
  rw [← sum_mul,ht,one_mul] at hs
  exact not_lt_of_ge hc hs

end PCTSP.EJ
