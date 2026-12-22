module

public import PCTSP.Basic

@[expose] public section

/-! The rooted cut relaxation and the integral graph model. -/
namespace PCTSP.Model
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E]

structure Feasible (g : Graph V E) (r : V) (x : E → ℚ) (y : V → ℚ) : Prop where
  hx : ∀ e, 0 ≤ x e
  hy0 : ∀ v, 0 ≤ y v
  hy1 : ∀ v, y v ≤ 1
  hyr : y r = 1
  hcut : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ mass x (g.cut S)

structure Tour (g : Graph V E) (r : V) (W : Finset V) (n : E → ℕ) : Prop where
  root : r ∈ W
  supp : ∀ e, 0 < n e → g.a e ∈ W ∧ g.b e ∈ W
  conn : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, v ∈ W → 0 < ∑ e ∈ g.cut S, n e
  even : ∀ S, Even (∑ e ∈ g.cut S, n e)

def ind {α : Type} [DecidableEq α] (H : Finset α) (e : α) : ℚ := if e ∈ H then 1 else 0

def counts (n : E → ℕ) (e : E) : ℚ := n e

def value [Fintype V] (c : E → ℚ) (π : V → ℚ) (W : Finset V) (n : E → ℕ) : ℚ :=
  cost c (counts n) + ∑ v, if v ∈ W then 0 else π v

def lp [Fintype V] (c : E → ℚ) (π y : V → ℚ) (x : E → ℚ) : ℚ :=
  cost c x + ∑ v, (1-y v)*π v

end PCTSP.Model
