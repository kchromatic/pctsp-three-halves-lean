module

public import PCTSP.Growth

@[expose] public section

/-! At most two active components can increase an edge load. Each
individual budget is spent at rate zero or one. These are bounds on
the actual profiles used in the growth construction. -/
namespace PCTSP.Growth
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
    {s : Run g Q flag c β}

namespace Rates
variable (d : Rates s)

theorem speed_vertex (v : V) : d.q.spent v = 0 ∨ d.q.spent v = 1 := by
  obtain ⟨A,ha,hv⟩ := s.f.cover v
  have he : d.q.spent v = d.q.pay A v := by
    unfold Profile.spent
    rw [sum_eq_single A]
    · intro B _ hn
      by_cases h : B ∈ s.f.P
      · exact d.q.outside B v fun hb => hn (s.f.unique _ h _ ha v hb hv)
      exact d.q.no_pay B (d.q.no_time B (d.support B h)) v
    · simp
  rw [he]
  exact d.binaryPay A v

theorem speed_edge (e : E) :
    d.q.load g e = 0 ∨ d.q.load g e = 1 ∨ d.q.load g e = 2 := by
  obtain ⟨A,ha,h1⟩ := s.f.cover (g.a e)
  obtain ⟨B,hb,h2⟩ := s.f.cover (g.b e)
  let r (C) : ℚ := if e ∈ g.cut C then d.q.grow C else 0
  have binary (C) : r C = 0 ∨ r C = 1 := by
    by_cases h : e ∈ g.cut C
    · simpa only [r,ite_eq_left h] using d.binaryGrow C
    simp [r,h]
  have hsum : d.q.load g e = ∑ C ∈ ({A,B} : Finset (Finset V)), r C := by
    symm
    refine sum_subset (subset_univ _) ?_
    intro C _ hn
    by_cases hc : C ∈ s.f.P
    · have hnot : e ∉ g.cut C := by
        intro he
        apply hn
        rcases (mem_filter.mp he).2 with ⟨h,_⟩|⟨h,_⟩
        · exact mem_insert.mpr (.inl (s.f.unique _ hc _ ha _ h h1))
        exact mem_insert_of_mem (mem_singleton.mpr (s.f.unique _ hc _ hb _ h h2))
      exact ite_eq_right hnot
    simp [r,d.q.no_time C (d.support C hc)]
  rw [hsum]
  by_cases hn : A = B
  · subst A
    rcases binary B with h|h <;> simp [h]
  rw [sum_insert (by simp [hn]),sum_singleton]
  rcases binary A with h|h <;> rcases binary B with k|k <;> norm_num [h,k]

end Rates

omit [Fintype E] in
theorem Forest.count (f : Forest g Q) : f.P.card ≤ Fintype.card V := by
  classical
  let r (A : Finset V) (h : A ∈ f.P) := Classical.choose (f.nonempty A h)
  let a (i : ↥f.P) := r i.val i.property
  have mem (i : ↥f.P) : a i ∈ i.val := Classical.choose_spec (f.nonempty i.val i.property)
  have hi : Function.Injective a := by
    intro i j h
    exact Subtype.ext (f.unique i.val i.property j.val j.property (a i)
      (mem i) (h.symm ▸ mem j))
  simpa using Fintype.card_le_of_injective a hi

theorem Run.count (s : Run g Q flag c β) : s.potential ≤ 2 * Fintype.card V := by
  have hp := s.f.count
  have hv := card_le_univ s.remaining
  unfold potential
  omega

end PCTSP.Growth
