module

public import PCTSP.TwoBudgets
public import PCTSP.Ordered

@[expose] public section

/-! The latest manuscript's routing corollary has the new constants.
Li's fixed-number-of-pairs conversion remains an explicit premise. -/
namespace PCTSP.Ordered
open Model

variable {V : Type} [DecidableEq V] [Fintype V]
    {d : V → V → ℚ} {π : V → ℚ} {ε : ℚ} {h : ℕ}
    {r : V} {req : List V}

/-- Apply the exact ordered-tour equivalence to the latest strict
vertex estimate, with the loss epsilon cubed over 48 in Li's conversion.
The multipath guarantee itself is an input. -/
theorem ordered_transfer_v6 (hm : Split.Metric d) (hd : (r::req).Nodup)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hh : (r::req).length ≤ h)
    (li : ∀ κ : ℚ, 0 < κ → ∀ ps : List (V × V), ps.length ≤ h →
      Bound d π (3/2 - ε^3/16 + κ) (Paths (pairs V) ps)) :
    Bound d π (3/2 - ε^3/24) (Simple r req) := by
  have hc : ε^3 ≤ (1 : ℚ)^3 := pow_le_pow_left₀ he.le (by linarith) _
  have hli := li (ε^3/48) (by positivity)
  rw [TwoBudgets.routing_loss] at hli
  exact of_paths hm hd (by linarith) hh hli

end PCTSP.Ordered
