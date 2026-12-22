module

public import PCTSP.Strict

@[expose] public section

/-!
# Fixed subdivisions and one tour per instance

The vertex estimate is applied at a minimizing LP point, including on
disconnected graphs. We then apply the finite subdivision reduction once.
There is no optimization over integral mixed-prize solutions, and no
limit in the number of links, in these proofs.
-/

namespace PCTSP.Edges
open Model

/-- Turn pointwise domination into a single witness by minimizing the
rational LP. This also applies to the isolated-root instance. -/
theorem uniform_vertex {α : ℚ} (ha : 0 ≤ α) (h : VertexBound α) : UniformVertex α := by
  intro V E _ _ _ _ g r c π hc hp
  obtain ⟨x,y,hf,hmin⟩ := lp_min g r hc hp
  obtain ⟨W,n,ht,hb⟩ := h V E g r c π x y hc hp hf
  exact ⟨W,n,ht,fun x' y' hf' => hb.trans (mul_le_mul_of_nonneg_left (hmin _ _ hf') ha)⟩

theorem UniformMixed.mono {α β : ℚ} (h : UniformMixed α) (hab : α ≤ β) :
    UniformMixed β := by
  intro V E _ _ _ _ g r c p π hc hp hv
  obtain ⟨W,w,ht,hb⟩ := h V E g r c p π hc hp hv
  exact ⟨W,w,ht,fun x y q hf =>
    (hb x y q hf).trans (mul_le_mul_of_nonneg_right hab (mixed_nonneg hc hp hv hf))⟩

theorem uniform_vertex_three_halves : UniformVertex (3/2) :=
  uniform_vertex (by norm_num) vertex_gap

/-- With n interior vertices, each chain has m = n+1 links. -/
theorem uniform_subdivision_three_halves {n : ℕ} (hn : 0 < n) :
    UniformMixed (3/2 * ((n : ℚ)+1)/n) :=
  uniform_subdivision uniform_vertex_three_halves hn

/-- The non-strict vertex bound gives 3/2 + η for mixed penalties
with a single subdivision of predetermined size. -/
theorem uniform_mixed_eta {η : ℚ} (hη : 0 < η) : UniformMixed (3/2 + η) := by
  let n := ⌈(3/2)/η⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hsize : (3/2)/η ≤ (n : ℚ) := Nat.ceil_le.mp le_rfl
  apply (uniform_subdivision_three_halves hn).mono
  apply (div_le_iff₀ hn').mpr
  linarith only [(div_le_iff₀ hη).mp hsize]

section Strict
variable {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
  (metric : ∀ (A : Type) [Fintype A] [DecidableEq A], MetricRounding A ε)
include he he' metric

theorem uniform_vertex_strict : UniformVertex (3/2 - ε^3/24) := by
  apply uniform_vertex _ (strict_gap he he' metric)
  linarith [pow_le_pow_left₀ he.le he' 3]

theorem uniform_strict_ratio {n : ℕ} (hn : 0 < n) :
    UniformMixed ((3/2 - ε^3/24) * ((n : ℚ)+1)/n) :=
  uniform_subdivision (uniform_vertex_strict he he' metric) hn

/-- The specified finite choice m = 1 + ceil(108/ε³) and its simplified
strict ratio. The same decoded tour works for all feasible LP points. -/
theorem uniform_subdivision_strict : UniformMixed (3/2 - ε^3/36) := by
  let n := ⌈108/ε^3⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hsize : 108/ε^3 ≤ (n : ℚ) := Nat.ceil_le.mp le_rfl
  exact (uniform_strict_ratio he he' metric hn).mono (strict_constant he hsize)

end Strict

theorem uniform_subdivision_kko
    (metric : ∀ (A : Type) [Fintype A] [DecidableEq A], MetricRounding A Transfer.kko) :
    UniformMixed (3/2 - (1/10^108)/36) := by
  rw [← Transfer.kko_cube]
  exact uniform_subdivision_strict Transfer.kko_pos Transfer.kko_range metric

end PCTSP.Edges
