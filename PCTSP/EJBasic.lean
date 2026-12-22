module

public import PCTSP.Joins

@[expose] public section

namespace PCTSP.EJ
open Finset Model

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def Feas (g : Graph V E) (T : Finset V) (z : E → ℚ) : Prop :=
  (∀ e, 0 ≤ z e) ∧ ∀ S, oddCut T S → 1 ≤ mass z (g.cut S)

/-- The marginals of this finite convex combination of T-joins are bounded by z. -/
def Dist (g : Graph V E) (T : Finset V) (z : E → ℚ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℚ) (J : I → Finset E),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i, 0 < p i → Join g T (J i)) ∧ ∀ e, (∑ i, p i * ind (J i) e) ≤ z e

end PCTSP.EJ
