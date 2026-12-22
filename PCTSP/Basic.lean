module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.ByContra
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section

namespace PCTSP
open Finset

structure Graph (V E : Type) where
  a : E → V
  b : E → V

variable {V E : Type}

def Graph.cut [DecidableEq V] [Fintype E] (g : Graph V E) (S : Finset V) : Finset E :=
  univ.filter fun e => (g.a e ∈ S ∧ g.b e ∉ S) ∨ (g.b e ∈ S ∧ g.a e ∉ S)

def cost [Fintype E] (c x : E → ℚ) : ℚ := ∑ e, c e * x e
def mass (x : E → ℚ) (F : Finset E) : ℚ := ∑ e ∈ F, x e
def oddCut [DecidableEq V] (T S : Finset V) : Prop := Odd (T ∩ S).card

end PCTSP
