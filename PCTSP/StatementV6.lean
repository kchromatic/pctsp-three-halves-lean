module

public import PCTSP.MainAlgorithmV6

@[expose] public section

/-! Fully expanded version of the updated mathematical approximation theorem. -/
namespace PCTSP.Statement
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- Unconditional upper bound on the gap of the rooted cut relaxation,
without abbreviations for connectivity, the cut constraints or the
objective functions. -/
theorem three_halves_v6 [DecidableEq E] (a b : E → V) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      ∃ e, (a e ∈ S ∧ b e ∉ S) ∨ (b e ∈ S ∧ a e ∉ S))
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ (W : Finset V) (n : E → ℕ), Model.Walk ⟨a,b⟩ r r W n ∧
      ∀ (x : E → ℝ) (y : V → ℝ), (∀ e, 0 ≤ x e) → (∀ v, 0 ≤ y v) →
       (∀ v, y v ≤ 1) → y r = 1 →
       (∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ ∑ e ∈
        univ.filter (fun e => (a e ∈ S ∧ b e ∉ S) ∨ (b e ∈ S ∧ a e ∉ S)), x e) →
       (∑ e, (c e : ℝ) * n e) + (∑ v, if v ∈ W then (0 : ℝ) else π v) ≤
          3/2 * ((∑ e, (c e : ℝ) * x e) + (∑ v, (1-y v)*(π v : ℝ))) := by
  have hh : Model.Connected (Graph.mk a b) := by
    intro S h h'
    obtain ⟨e,he⟩ := conn S h h'
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  obtain ⟨W,n,hw,hb⟩ := Model.pctsp_real_epigraph_v6 _ r c π hh hc hp
  refine ⟨W,n,hw,?_⟩
  intro x y hx hy hy' hr hcuts
  simpa only [Model.realLP,Model.value,cost,Model.counts,Rat.cast_add,Rat.cast_sum,
    Rat.cast_mul,Rat.cast_natCast,apply_ite Rat.cast,Rat.cast_zero] using
    hb x y ⟨hx,hy,hy',hr,hcuts⟩

end PCTSP.Statement
