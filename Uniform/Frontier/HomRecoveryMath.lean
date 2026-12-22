module

public import Uniform.Frontier.HomPruneMath
public import Uniform.Frontier.AlternativeMargin

@[expose] public section


/-!
A minimal feasible support determines all coordinates. For each
positive coordinate use the same perturbation as in the quantitative
alternative. If that coordinate were free, support reduction would
produce a smaller feasible support. This proves uniqueness even for
signed solutions of the restricted equations.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Finset BinarySystem

variable {I J : Type} [Fintype I] [DecidableEq I]

theorem recovery (M : I → J → ℤ) (S : Finset I) (hp : possible M S)
    (hm : ∀ x, Normal M x → pos x ⊆ S → ∀ i ∈ S, i ∈ pos x) :
    ∃ x, Normal M x ∧ Normal (restrict M S) x ∧
      ∀ y : I → ℝ, (∑ i, y i) = 1 → (∀ j, ∑ i, (restrict M S i j : ℝ) * y i = 0) →
        y = x := by
  obtain ⟨x,hx,hs⟩ := hp
  have ht : Normal (restrict M S) x := restrict_iff.mpr ⟨hx,hs⟩
  refine ⟨x,hx,ht,?_⟩
  intro y hy he
  let g (i : I) := y i - x i
  have hg (j : J ⊕ I) : ∑ i, (restrict M S i j : ℝ) * g i = 0 := by
    simp only [g,mul_sub,sum_sub_distrib,he,ht.2.2,sub_self]
  have hoff (i : I) (hi : i ∉ pos x) : g i = 0 := by
    have hn : i ∉ S := fun h => hi (hm x hx hs i h)
    have h := hg (.inr i)
    rw [sum_eq_single i] at h
    · simpa [restrict,hn] using h
    · intro k _ hki
      simp [restrict,hki]
    · simp
  funext i
  apply sub_eq_zero.mp
  change g i = 0
  by_cases hi : i ∈ pos x
  · let T := fun j k => M k j
    have hlock : Alternative.Margin.Locked T i x := by
      by_contra hn
      obtain ⟨z,hz,hl⟩ := Alternative.Margin.shrink
        ⟨hx.1,hx.2.1,hx.2.2,(mem_filter.mp hi).2⟩ hn
      have hf : Normal M z := ⟨hz.1,hz.2.1,hz.2.2.1⟩
      exact hl.2 (Subset.trans hs (hm z hf (Subset.trans hl.1 hs)))
    exact hlock g hoff (by rw [show (∑ k, g k) = ∑ k, (y k - x k) from rfl,
      sum_sub_distrib,hy,hx.2.1,sub_self]) (fun j => hg (.inl j))
  · exact hoff _ hi

#print axioms recovery
end WTAP.Frontier.Hom
