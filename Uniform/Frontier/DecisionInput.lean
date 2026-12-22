module

public import Uniform.Frontier.System
public import Uniform.Frontier.FeasibleSpec

@[expose] public section


/-!
Input to the uniform feasibility test. Carry the number of columns separately
so systems with no equations have an unambiguous representation.
-/
namespace WTAP.Frontier.Decision
open WTAP.Time Turing.MultiTapeTM

abbrev Data := ℕ × ScheduleData.SystemBits
abbrev dataEnc := encProd encUnary ScheduleData.systemEnc

def encode {I J : Type} (cols : List I) (rows : List J) (A : Schedule.System I J) : Data :=
  (cols.length, A.den, rows.map A.rhs, rows.map fun j => cols.map (fun i => A.entry i j))

def Decides (oracle : Data → Bool) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (cols : List I) (rows : List J)
    (A : Schedule.System I J), cols.Nodup → (∀ i, i ∈ cols) →
      rows.Nodup → (∀ j, j ∈ rows) → (oracle (encode cols rows A) = true ↔ ∃ x, A.feasible x)

noncomputable def enumeration {I : Type} (xs : List I) (hn : xs.Nodup) (hc : ∀ i, i ∈ xs) :
    Fin xs.length ≃ I :=
  Equiv.ofBijective xs.get ⟨List.nodup_iff_injective_get.mp hn,
    fun i => List.mem_iff_get.mp (hc i)⟩

end WTAP.Frontier.Decision
