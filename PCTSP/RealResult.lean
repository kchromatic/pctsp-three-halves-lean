module

public import Mathlib.Data.Rat.Cast.Lemmas
public import PCTSP.Strict
public import PCTSP.RealLP

@[expose] public section

namespace PCTSP.Model
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Comparison with *real* feasible points using the same fixed output
walk and the same rational input data. -/
theorem pctsp_real (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧
      ∀ x y, RealFeasible g r x y → (value c π W n : ℝ) ≤ 3/2 * realLP c π y x := by
  obtain ⟨x,y,hf,hmin⟩ := lp_real_min g r hc hp
  obtain ⟨W,n,hw,hb⟩ := pctsp g r c π conn hc hp
  refine ⟨W,n,hw,fun x' y' p => ?_⟩
  have hh : (value c π W n : ℝ) ≤ 3/2 * (lp c π y x : ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (hb x y hf)
  exact hh.trans (mul_le_mul_of_nonneg_left (hmin x' y' p) (by norm_num))

theorem strict_real {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : MetricRounding V ε)
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧ ∀ x y, RealFeasible g r x y →
      (value c π W n : ℝ) ≤ (3/2 - (ε : ℝ)^3/24) * realLP c π y x := by
  obtain ⟨x,y,hf,hmin⟩ := lp_real_min g r hc hp
  obtain ⟨W,n,hw,hb⟩ := strict_point he he' metric conn hc hp hf
  have hnn : 0 ≤ 3/2 - (ε : ℝ)^3/24 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ (ε : ℝ) by exact_mod_cast he.le)
      (show (ε : ℝ) ≤ 1/2 by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr he') 3
    linarith
  refine ⟨W,n,hw,fun x' y' p => ?_⟩
  have hh : (value c π W n : ℝ) ≤ (3/2 - (ε : ℝ)^3/24) * (lp c π y x : ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hb
  exact hh.trans (mul_le_mul_of_nonneg_left (hmin x' y' p) hnn)

end PCTSP.Model
