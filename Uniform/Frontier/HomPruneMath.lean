module

public import Uniform.Frontier.HomCore

@[expose] public section


/-!
The extra diagonal rows are exactly the support restriction.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Finset
variable {I J : Type}

theorem restrict_iff [Fintype I] [DecidableEq I] {M : I → J → ℤ}
    {S : Finset I} {x : I → ℝ} :
    Normal (restrict M S) x ↔ Normal M x ∧ BinarySystem.pos x ⊆ S := by
  have diag (i : I) : (∑ k, (restrict M S k (.inr i) : ℝ) * x k) =
      if i ∉ S then x i else 0 := by
    rw [sum_eq_single i]
    · by_cases hi : i ∈ S <;> simp [restrict,hi]
    · intro k _ hki
      simp [restrict,hki]
    · simp
  constructor
  · intro h
    refine ⟨⟨h.1,h.2.1,fun j => h.2.2 (.inl j)⟩,?_⟩
    intro i hi
    by_contra hb
    have hh := h.2.2 (.inr i)
    rw [diag,ite_eq_left hb] at hh
    exact (mem_filter.mp hi).2.ne hh.symm
  · rintro ⟨h,hs⟩
    refine ⟨h.1,h.2.1,?_⟩
    rintro (j|i)
    · exact h.2.2 j
    rw [diag]
    split
    · next hn =>
      exact le_antisymm (le_of_not_gt fun hp => hn (hs (mem_filter.mpr ⟨mem_univ _,hp⟩))) (h.1 i)
    · rfl

#print axioms restrict_iff
end WTAP.Frontier.Hom
