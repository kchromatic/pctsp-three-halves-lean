module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Uniform.Frontier.AlternativeMatrix

@[expose] public section


/-!
A homogeneous integer system. Each variable indexes one row of M,
and each equation indexes one column. The tape stores one vector per
equation, with the variable count explicit even when there are no equations.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Turing.MultiTapeTM

abbrev Data := ℕ × List (List ℤ)
abbrev dataEnc := encProd encUnary (encList (encList encIntBin))

variable {I J : Type}

def encode (cols : List I) (rows : List J) (M : I → J → ℤ) : Data :=
  (cols.length,rows.map fun j => cols.map fun i => M i j)

def Normal [Fintype I] (M : I → J → ℤ) (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ j, ∑ i, (M i j : ℝ) * x i = 0

def restrict [DecidableEq I] (M : I → J → ℤ) (S : Finset I) : I → J ⊕ I → ℤ :=
  fun i => Sum.elim (M i) (fun k => if i = k ∧ i ∉ S then 1 else 0)

def possible [Fintype I] (M : I → J → ℤ) (S : Finset I) :=
  ∃ x, Normal M x ∧ BinarySystem.pos x ⊆ S

def Decides (oracle : Data → Bool) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (cols : List I) (rows : List J)
    (M : I → J → ℤ), cols.Nodup → (∀ i, i ∈ cols) →
      rows.Nodup → (∀ j, j ∈ rows) → (oracle (encode cols rows M) = true ↔ ∃ x, Normal M x)

end WTAP.Frontier.Hom
