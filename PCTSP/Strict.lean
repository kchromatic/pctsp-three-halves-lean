module

public import PCTSP.Result
public import PCTSP.Optimum
public import PCTSP.EdgeUniform

@[expose] public section

namespace PCTSP.Model
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The uniform version of the strict transfer: minimize the finite
rational LP before choosing the adaptive budgets. -/
theorem strict_pctsp {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : MetricRounding V ε)
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧
      ∀ x y, Feasible g r x y → value c π W n ≤ (3/2 - ε^3/24) * lp c π y x := by
  obtain ⟨x,y,p,h⟩ := lp_min g r hc hp
  obtain ⟨W,n,hw,hv⟩ := strict_point he he' metric conn hc hp p
  have hnn : 0 ≤ 3/2 - ε^3/24 := by
    have hh := pow_le_pow_left₀ he.le he' 3
    linarith
  exact ⟨W,n,hw,fun x' y' p' => hv.trans (mul_le_mul_of_nonneg_left (h x' y' p') hnn)⟩

/-- Numerical specialization: the metric theorem at 10^(-36) remains
an explicit premise, not a foundational assumption. -/
theorem at_kko (metric : MetricRounding V Transfer.kko)
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧
      ∀ x y, Feasible g r x y →
        value c π W n ≤ (3/2 - (1/10^108)/24) * lp c π y x := by
  rw [← Transfer.kko_cube]
  exact strict_pctsp Transfer.kko_pos Transfer.kko_range metric g r c π conn hc hp

theorem uniform_mixed_gap : Edges.UniformMixed (3/2) :=
  Edges.uniform_mixed mixed_gap

end PCTSP.Model
