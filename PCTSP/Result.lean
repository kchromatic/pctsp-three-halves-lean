module

public import PCTSP.Run
public import PCTSP.Dist
public import PCTSP.EJExtreme
public import PCTSP.EJTight
public import PCTSP.Extension

@[expose] public section

/-! The LP-relative statements. These are theorems about the existence
and quality of walks. They make no assertion about machine running time. -/
namespace PCTSP.Model
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {g : Graph V E} {r : V} {c x : E → ℚ} {π y : V → ℚ}

theorem domination (g : Graph V E) (T : Finset V) : JoinDomination g T :=
  EJ.dist_domination (EJ.edmonds_johnson (fun _ _ _ _ _ _ _ _ => EJ.extreme_step) V E g T)

/-- One actual closed walk, independent of the LP point. -/
theorem pctsp (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧
      ∀ x y, Feasible g r x y → value c π W n ≤ 3/2 * lp c π y x := by
  obtain ⟨a⟩ := exists_run r conn hc hp (β := fun v => 3 * π v / 8)
    (fun v => div_nonneg (mul_nonneg (by norm_num) (hp v)) (by norm_num))
  exact ⟨a.W,a.output,three_halves a (domination g a.T) hp⟩

/-- Ratio with respect to every integral competitor, not just an optimum. -/
theorem pctsp_integral (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧
      ∀ U m, Walk g r r U m → value c π W n ≤ 3/2 * value c π U m := by
  obtain ⟨W,n,hw,hb⟩ := pctsp g r c π conn hc hp
  refine ⟨W,n,hw,fun U m h => ?_⟩
  rw [← lp_value (W := U) (n := m)]
  exact hb _ _ h.tour.feasible

/-- Metric subtour rounding is the only extra mathematical hypothesis
in the following strict transfer for a given LP point. -/
theorem strict_point {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : MetricRounding V ε) (conn : Connected g)
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) (p : Feasible g r x y) :
    ∃ W n, Walk g r r W n ∧ value c π W n ≤ (3/2 - ε^3/24) * lp c π y x := by
  obtain ⟨a⟩ := exists_run r conn hc hp
    (β := fun v => Transfer.rho (y v) * π v)
    (fun v => mul_nonneg (Transfer.rho_nonneg (p.hy1 v)) (hp v))
  exact adaptive a (domination g a.T) p hc hp he he' (route_of_metric conn hc he' metric r)

theorem vertex_gap : Edges.VertexBound (3/2) := by
  apply extend_bound
  intro V E _ _ _ _ g r c π x y h hc hp p
  obtain ⟨W,n,hw,hb⟩ := pctsp g r c π h hc hp
  exact ⟨W,n,hw.tour,hb x y p⟩

theorem mixed_gap : Edges.MixedBound (3/2) := Edges.mixed_of_vertex vertex_gap

theorem strict_gap {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : ∀ (A : Type) [Fintype A] [DecidableEq A], MetricRounding A ε) :
    Edges.VertexBound (3/2 - ε^3/24) := by
  apply extend_bound
  intro V E _ _ _ _ g r c π x y h hc hp p
  obtain ⟨W,n,hw,hb⟩ := strict_point he he' (metric V) h hc hp p
  exact ⟨W,n,hw.tour,hb⟩

theorem mixed_strict_gap {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : ∀ (A : Type) [Fintype A] [DecidableEq A], MetricRounding A ε) :
    Edges.MixedBound (3/2 - ε^3/24) ∧ Edges.MixedBound (3/2 - ε^3/36) :=
  ⟨Edges.mixed_of_vertex (strict_gap he he' metric),
   Edges.strict_transfer he (strict_gap he he' metric)⟩

end PCTSP.Model
