module

public import PCTSP.Walk
public import PCTSP.Transfer

@[expose] public section

namespace PCTSP.Model
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Terminal-cut rounding on the original graph, including expansion
of the metric tour into a named-edge walk. -/
def Route (g : Graph V E) (r : V) (c : E → ℚ) (ε : ℚ) : Prop :=
  ∀ (H : Finset V) (z : E → ℚ), r ∈ H → (∀ e, 0 ≤ z e) → Transfer.TerminalCuts g H z →
    ∃ (W : Finset V) (n : E → ℕ), Walk g r r W n ∧ H ⊆ W ∧
      cost c (counts n) ≤ (3/2 - ε) * cost c z

end PCTSP.Model
