module

public import PCTSP.History

@[expose] public section

/-! The disjoint union of the merger histories of the current components. -/

namespace PCTSP.Growth
open Finset Scan
variable {V E : Type} [DecidableEq V] [DecidableEq E]

structure Forest (g : Graph V E) (Q : Finset V) where
  P : Finset (Finset V)
  Dof : Finset V → Finset E
  famOf : Finset V → Finset (Finset V)
  hist : ∀ A ∈ P, History g Q A (Dof A) (famOf A)
  nonempty : ∀ A ∈ P, A.Nonempty
  cover : ∀ v, ∃ A ∈ P, v ∈ A
  unique : ∀ A ∈ P, ∀ B ∈ P, ∀ v ∈ A, v ∈ B → A = B
  base : ∃ A ∈ P, Q ⊆ A

namespace Forest
variable {g : Graph V E} {Q : Finset V} (f : Forest g Q)

def fam := f.P.biUnion f.famOf
def D := f.P.biUnion f.Dof

theorem top {A : Finset V} (h : A ∈ f.P) : A ∈ f.fam :=
  mem_biUnion.mpr ⟨A, h, (f.hist A h).top⟩

theorem nested {X A : Finset V} (hx : X ∈ f.fam) (ha : A ∈ f.P)
    {v : V} (hvx : v ∈ X) (hva : v ∈ A) : X ⊆ A := by
  obtain ⟨B,hb,hx⟩ := mem_biUnion.mp hx
  have hs := (f.hist _ hb).sub _ hx
  rw [← f.unique B hb A ha v (hs hvx) hva]
  exact hs

theorem disjoint {A B : Finset V} (ha : A ∈ f.P) (hb : B ∈ f.P)
    (hne : A ≠ B) : Disjoint A B :=
  disjoint_left.mpr fun v h1 h2 => hne (f.unique A ha B hb v h1 h2)

end Forest
end PCTSP.Growth
