module

public import PCTSP.Basic

@[expose] public section

/-! A merger history for one current component. -/
namespace PCTSP.Scan
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E]

inductive History (g : Graph V E) (Q : Finset V) :
    Finset V → Finset E → Finset (Finset V) → Prop
  | start (W : Finset V) (h : W ⊆ Q ∨ W.card ≤ 1) : History g Q W ∅ {W}
  | merge {A B : Finset V} {DA DB : Finset E} {famA famB : Finset (Finset V)}
      (p : History g Q A DA famA) (q : History g Q B DB famB) (dis : Disjoint A B)
      (e : E) (cross : (g.a e ∈ A ∧ g.b e ∈ B) ∨ (g.b e ∈ A ∧ g.a e ∈ B)) :
      History g Q (A ∪ B) (insert e (DA ∪ DB)) (insert (A ∪ B) (famA ∪ famB))

namespace History
variable {g : Graph V E} {Q W : Finset V} {D : Finset E} {fam : Finset (Finset V)}
    (p : History g Q W D fam)
include p

theorem top : W ∈ fam := by
  cases p <;> simp

theorem sub : ∀ S ∈ fam, S ⊆ W := by
  induction p with
  | start W _ => simp
  | merge _ _ _ _ _ ih jh =>
    intro S h
    rcases mem_insert.mp h with rfl|hs
    · exact Subset.refl _
    rcases mem_union.mp hs with hl|hr
    · exact Subset.trans (ih S hl) subset_union_left
    · exact Subset.trans (jh S hr) subset_union_right

theorem ends : ∀ e ∈ D, g.a e ∈ W ∧ g.b e ∈ W := by
  induction p with
  | start _ _ => simp
  | merge _ _ _ e cross ih jh =>
    intro f h
    rcases mem_insert.mp h with rfl|hf
    · rcases cross with ⟨hl,hr⟩|⟨hl,hr⟩
      · exact ⟨mem_union_left _ hl,mem_union_right _ hr⟩
      · exact ⟨mem_union_right _ hr,mem_union_left _ hl⟩
    rcases mem_union.mp hf with hl|hr
    · exact ⟨mem_union_left _ (ih _ hl).1,mem_union_left _ (ih _ hl).2⟩
    · exact ⟨mem_union_right _ (jh _ hr).1,mem_union_right _ (jh _ hr).2⟩

end History
end PCTSP.Scan
