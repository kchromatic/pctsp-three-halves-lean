module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Rational ellipsoid update from the manuscript's internal machine appendix. -/
namespace PCTSP.RationalEllipsoid

open Matrix
open scoped BigOperators

abbrev Vec (m : ℕ) := Fin m → ℚ
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℚ

def H (m : ℕ) : ℕ := 64*m^3
def Q (m : ℕ) : ℕ := m*H m
def eps (m : ℕ) : ℚ := 1 / (64*(m:ℚ)^3)
def theta {m : ℕ} (w : Vec m) : ℚ := dotProduct w w
def rankOne {m : ℕ} (w : Vec m) : Mat m := Matrix.vecMulVec w w
def shape {m : ℕ} (e : ℚ) (w : Vec m) (A : Mat m) : Mat m :=
  (1+16*e^2) • (A*(1-e • rankOne w))
def center {m : ℕ} (e : ℚ) (w c : Vec m) (A : Mat m) : Vec m :=
  c - (4*e) • (A *ᵥ w)
def ball {m : ℕ} (y : Vec m) : Prop := theta y ≤ 1
def ellipsoid {m : ℕ} (c : Vec m) (A : Mat m) (x : Vec m) : Prop :=
  ∃ y, ball y ∧ x=c+A*ᵥy

end PCTSP.RationalEllipsoid
