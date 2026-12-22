module

public import PCTSP.Stages

@[expose] public section

/-!
Interface returned by the event construction. The flag is true for
the first growth (active base), false for the second growth.
-/
namespace PCTSP.Growth
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

structure Finished (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ)
    where
  f : Forest g Q
  elapsed : Finset V → ℚ
  grow : Finset V → ℚ
  pay : Finset V → V → ℚ
  equal : ∀ u v : V, (∑ C ∈ f.fam, if u ∈ C then elapsed C else 0) =
      ∑ C ∈ f.fam, if v ∈ C then elapsed C else 0
  nonneg : ∀ C ∈ f.fam, 0 ≤ grow C
  short : ∀ C ∈ f.fam, grow C ≤ elapsed C
  load : ∀ e, (∑ C ∈ f.fam, if e ∈ g.cut C then grow C else 0) ≤ c e
  tight : ∀ e ∈ f.D, c e = ∑ C ∈ f.fam, if e ∈ g.cut C then grow C else 0
  paid : ∀ C ∈ f.fam, (∑ v, pay C v) = if Disjoint C Q then grow C else 0
  positive : ∀ C ∈ f.fam, ∀ v, 0 ≤ pay C v
  member : ∀ C ∈ f.fam, ∀ v, 0 < pay C v → v ∈ C
  budget : ∀ v, (∑ C ∈ f.fam, pay C v) ≤ β v
  inactive : flag = false → ∀ C ∈ f.fam, 0 < grow C → Disjoint C Q
  frozen : ∀ C ∈ f.fam, grow C < elapsed C → Disjoint C Q → ∀ v ∈ C,
    (∑ S ∈ f.fam, pay S v) = β v ∧ (∀ S ∈ f.fam, pay S v ≠ 0 → S ⊆ C)
  final : ∀ C ∈ f.P, Disjoint C Q → ∀ v ∈ C,
    (∑ S ∈ f.fam, pay S v) = β v ∧ (∀ S ∈ f.fam, pay S v ≠ 0 → S ⊆ C)
  spanning : flag = true → f.P = {univ}

end PCTSP.Growth
