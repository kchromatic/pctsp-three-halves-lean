module

public import PCTSP.Growth
public import PCTSP.Construct
public import PCTSP.Closure

@[expose] public section

namespace PCTSP.Model
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {g : Graph V E} {r : V} {c : E → ℚ} {π β : V → ℚ}

/-- The two growths exist; in particular a fixed-budget run does not
require an LP optimizer. -/
theorem exists_run (r : V) (conn : Connected g) (hc : ∀ e, 0 ≤ c e)
    (hp : ∀ v, 0 ≤ π v) (hb : ∀ v, 0 ≤ β v) :
    Nonempty (Run g r c π β) := by
  obtain ⟨d⟩ := Growth.exists_finished g {r} true c β conn (singleton_nonempty _) hc hb
  exact construct conn d fun K h => Growth.exists_finished g K false c (fun v => π v / 4)
    conn ⟨r,h⟩ hc (fun v => div_nonneg (hp v) (by norm_num))

end PCTSP.Model
