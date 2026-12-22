module

public import PCTSP.Entrances
public import PCTSP.LowParity

@[expose] public section

/-! The structural data used in §4. Neither the LP point nor any
cost estimate appears among the scan conditions. -/

namespace PCTSP.First
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Orient the edges selected by a rescan, restricted to K. -/
structure Rescan (g : Graph V E) (fam : Finset (Finset V)) (K R : Finset V)
    (B : Finset E) where
  F : Finset E
  head : E → V
  sub : F ⊆ B
  ends : ∀ e ∈ F, head e = g.a e ∨ head e = g.b e
  reach : ∀ v ∈ K, ∃ w ∈ R, Reach g F v w
  one : ∀ C ∈ fam, enter g F head C ≤ 1
  zero : ∀ C ∈ fam, ¬Disjoint R C → enter g F head C = 0

/-- A first growth and its pruned tree, specified by the structural facts
of §3. 'elapsed' includes the time spent inactive. Payments are zero on
the root side, since the base is active for free. -/
structure Trace (g : Graph V E) (r : V) (c : E → ℚ) (β : V → ℚ) (K T : Finset V)
    (B : Finset E) where
  fam : Finset (Finset V)
  elapsed : Finset V → ℚ
  grow : Finset V → ℚ
  pay : Finset V → V → ℚ
  head : E → V
  equal : ∀ u v : V, (∑ C ∈ fam, if u ∈ C then elapsed C else 0) =
      ∑ C ∈ fam, if v ∈ C then elapsed C else 0
  nonneg : ∀ C ∈ fam, 0 ≤ grow C
  short : ∀ C ∈ fam, grow C ≤ elapsed C
  load : ∀ e, (∑ C ∈ fam, if e ∈ g.cut C then grow C else 0) ≤ c e
  tight : ∀ e ∈ B, c e = ∑ C ∈ fam, if e ∈ g.cut C then grow C else 0
  paid : ∀ C ∈ fam, (∑ v, pay C v) = if r ∈ C then 0 else grow C
  positive : ∀ C ∈ fam, ∀ v, 0 ≤ pay C v
  member : ∀ C ∈ fam, ∀ v, 0 < pay C v → v ∈ C
  budget : ∀ v, (∑ C ∈ fam, pay C v) ≤ β v
  spent : ∀ v ∉ K, (∑ C ∈ fam, pay C v) = β v
  outside : ∀ C ∈ fam, ∀ v ∉ K, 0 < pay C v → Disjoint K C
  root : r ∈ K
  support : ∀ e ∈ B, g.a e ∈ K ∧ g.b e ∈ K
  terminals : T ⊆ K
  parity : ∀ S : Finset V, (B ∩ g.cut S).card % 2 = (T ∩ S).card % 2
  ends : ∀ e ∈ B, head e = g.a e ∨ head e = g.b e
  one : ∀ C ∈ fam, enter g B head C ≤ 1
  zero : ∀ C ∈ fam, r ∈ C → enter g B head C = 0
  frozen : ∀ C ∈ fam, grow C < elapsed C → r ∉ C → ¬ Disjoint K C →
    2 ≤ (B ∩ g.cut C).card
  rescan : ∀ R ⊆ K, r ∈ R → Rescan g fam K R B

end PCTSP.First
