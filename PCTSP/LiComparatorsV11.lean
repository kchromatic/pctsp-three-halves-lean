module

public import PCTSP.LiStrollV11

@[expose] public section

/-! The partial-solution relaxation applies to arbitrary lists of
prescribed pairs (including repeated endpoints) and to depot fleets. -/
namespace PCTSP.RoutingBase
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {I J U W : Finset V} {m n : E → ℕ}

theorem Partial.combine (h : Partial g I U m) (k : Partial g J W n) :
    Partial g (I ∪ J) (U ∪ W) (m+n) := by
  refine ⟨union_subset_union h.required k.required,?_,?_,?_⟩
  · intro e he
    simp only [Pi.add_apply,Nat.add_pos_iff_pos_or_pos] at he
    rcases he with he|he
    · exact ⟨mem_union_left _ (h.supp e he).1,mem_union_left _ (h.supp e he).2⟩
    · exact ⟨mem_union_right _ (k.supp e he).1,mem_union_right _ (k.supp e he).2⟩
  · intro S hd z hz hzW
    simp only [Pi.add_apply,sum_add_distrib]
    rcases mem_union.mp hzW with hzW|hzW
    · exact lt_of_lt_of_le (h.connected S (hd.mono_left subset_union_left) z hz hzW) (Nat.le_add_right _ _)
    · exact lt_of_lt_of_le (k.connected S (hd.mono_left subset_union_right) z hz hzW) (Nat.le_add_left _ _)
  · intro S hd
    simp only [Pi.add_apply,sum_add_distrib]
    exact (h.even S (hd.mono_left subset_union_left)).add (k.even S (hd.mono_left subset_union_right))

def terminals : List (V × V) → Finset V
  | [] => ∅
  | (a,b)::ps => terminalPair a b ∪ terminals ps

theorem paths_partial {ps : List (V × V)} (h : Ordered.Paths g ps W n) :
    Partial g (terminals ps) W n := by
  induction h with
  | nil => exact ⟨by simp [terminals],by simp,by simp,by simp⟩
  | @cons a b U W m n ps step tail ih =>
    exact (stroll_partial g a b (Ordered.orient step)).combine ih

theorem depot_partial (h : Routing.DepotGraph g I W n) : Partial g I W n :=
  ⟨h.depots,h.supp,fun S hd => h.conn S hd.symm,fun S _ => h.even S⟩

#print axioms paths_partial
#print axioms depot_partial
end PCTSP.RoutingBase
