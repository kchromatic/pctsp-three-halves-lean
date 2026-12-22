module

public import Uniform.Frontier.HomCore

@[expose] public section


/-!
Normalize any nonzero nonnegative kernel vector to unit total mass.
The converse uses the unit equation to exclude the zero vector.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Finset

theorem normal_iff {I J : Type} [Fintype I] (M : I → J → ℤ) :
    (∃ x, Normal M x) ↔ ∃ x, Alternative.Witness M x := by
  constructor
  · rintro ⟨x,hn,hs,hk⟩
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
    exact ⟨x,hn,⟨i,lt_of_le_of_ne (hn i) hi.symm⟩,hk⟩
  · rintro ⟨x,hn,⟨i,hi⟩,hk⟩
    have hs : 0 < ∑ k, x k :=
      sum_pos' (fun k _ => hn k) ⟨i,mem_univ _,hi⟩
    refine ⟨fun k => x k * (∑ l, x l)⁻¹,fun k => mul_nonneg (hn k) (inv_nonneg.mpr hs.le),?_,?_⟩
    · rw [← sum_mul,mul_inv_cancel₀ hs.ne']
    · intro j
      simp only [← mul_assoc,← sum_mul,hk,zero_mul]

#print axioms normal_iff
end WTAP.Frontier.Hom
