module

public import PCTSP.Edges
public import PCTSP.Walk

@[expose] public section

/-! Integral feasibility of the mixed relaxation and simultaneous bounds
against all LP witnesses, with one decoded tour per instance. -/

namespace PCTSP.Edges
open Finset Model

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Graph V E} {r : V} {W : Finset V} {w : E → ℕ}

def hits (w : E → ℕ) (e : E) : ℚ := if w e = 0 then 0 else 1

omit [DecidableEq E] [Fintype V] in
theorem integral_feasible (ht : Tour g r W w) :
    MixedLP g r (counts w) (ind W) (hits w) := by
  have h := ht.feasible
  refine ⟨h.hx,h.hy0,h.hy1,h.hyr,h.hcut,?_,?_,?_,?_⟩
  · intro e; unfold hits; split <;> norm_num
  · intro e
    unfold hits counts
    split
    · exact Nat.cast_nonneg _
    · next he => exact_mod_cast Nat.pos_of_ne_zero he
  · intro e
    by_cases he : w e = 0
    · simpa [hits,he] using h.hy0 (g.a e)
    · simp [hits,he,ind,(ht.supp e (Nat.pos_of_ne_zero he)).1]
  · intro e
    by_cases he : w e = 0
    · simpa [hits,he] using h.hy0 (g.b e)
    · simp [hits,he,ind,(ht.supp e (Nat.pos_of_ne_zero he)).2]

omit [DecidableEq E] in
theorem integral_value (c p : E → ℚ) (π : V → ℚ) :
    mixedValue c p π (counts w) (ind W) (hits w) = mixedIntegral c p π W w := by
  unfold mixedValue mixedIntegral cost charge counts
  rw [sum_add_distrib]
  congr 2
  · apply sum_congr rfl
    intro e _
    by_cases he : w e = 0 <;> simp [hits,he]
  · funext v
    by_cases hv : v ∈ W <;> simp [ind,hv]

def UniformMixed (α : ℚ) : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Graph A B) (o : A) (c p : B → ℚ) (π : A → ℚ),
    (∀ e, 0 ≤ c e) → (∀ e, 0 ≤ p e) → (∀ v, 0 ≤ π v) →
    ∃ W w, Tour G o W w ∧ ∀ x y q, MixedLP G o x y q →
      mixedIntegral c p π W w ≤ α * mixedValue c p π x y q

theorem uniform_mixed {α : ℚ} (h : MixedBound α) : UniformMixed α := by
  intro V E _ _ _ _ g r c p π hc hp hv
  obtain ⟨W,w,ht,ho⟩ := mixed_optimum g r p π hc
  refine ⟨W,w,ht,?_⟩
  intro x y q hf
  obtain ⟨W',w',ht',hb⟩ := h V E g r c p π x y q hc hp hv hf
  exact (ho _ _ ht').trans hb

theorem mixed_walk_bound {α : ℚ} (h : UniformMixed α)
    (g : Graph V E) (r : V) {c p : E → ℚ} {π : V → ℚ} (hc : ∀ e, 0 ≤ c e)
    (hp : ∀ e, 0 ≤ p e) (hv : ∀ v, 0 ≤ π v) :
    ∃ W w, Walk g r r W w ∧ ∀ W' w', Walk g r r W' w' →
      mixedIntegral c p π W w ≤ α * mixedIntegral c p π W' w' := by
  obtain ⟨W,w,ht,hu⟩ := h V E g r c p π hc hp hv
  refine ⟨W,w,ht.euler,?_⟩
  intro W' w' h'
  have hb := hu _ _ _ (integral_feasible h'.tour)
  rwa [integral_value] at hb

def UniformVertex (α : ℚ) : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Graph A B) (o : A) (c : B → ℚ) (π : A → ℚ),
    (∀ e, 0 ≤ c e) → (∀ v, 0 ≤ π v) →
    ∃ W w, Tour G o W w ∧ ∀ x y, Feasible G o x y →
      value c π W w ≤ α * lp c π y x

attribute [local instance] prodType sumType

/-- Only one call to the vertex guarantee is made, before any fractional
solution is specified. The same decoded tour works for all LP points. -/
theorem uniform_subdivision {α : ℚ} (ha : UniformVertex α) {n : ℕ} (hn : 0 < n) :
    UniformMixed (α * ((n : ℚ)+1)/n) := by
  intro V E _ _ _ _ g r c p π hc hp hv
  have hc' : ∀ t, 0 ≤ splitCost n c t :=
    fun t => div_nonneg (hc _) (by positivity)
  have hp' : ∀ t, 0 ≤ splitPenalty n p π t := by
    rintro (v|t)
    · exact hv v
    · exact div_nonneg (hp _) (by positivity)
  obtain ⟨U,z,ht,hu⟩ := ha _ _ (subdivide g n) (Sum.inl r) _ _ hc' hp'
  obtain ⟨j,hj⟩ := least_links z
  obtain ⟨W,hs,hw⟩ := decode_tour ht hj c p
  refine ⟨W,decode U z j c p,hw,?_⟩
  intro x y q h
  have hl := hu _ _ (subdivision_feasible h n)
  rw [subdivision_lp hn] at hl
  have hs' := (decode_cost hn ht hj hs hc hp hv).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℚ))).mpr
  linarith only [hs']

end PCTSP.Edges
