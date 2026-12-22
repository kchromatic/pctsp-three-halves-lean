module

public import PCTSP.ProjectedValueV13
public import PCTSP.TieBreakingV12

@[expose] public section

/-! Composition of the projected-price algorithm with value-only decoding.
The minimizer introduced in the correctness proof is never an input. -/
namespace PCTSP.ProjectedBoxV12
open Finset Model TieBreaking
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {T : Finset V}
variable (o : OrdinaryOracle g T) (D : Finset E) (i : E → ℕ) (b d : ℕ)
variable (l : E → ℚ) (U : Finset (Finset V)) (w : Finset V → ℚ)
variable (vs : List V) (es : List E)

def forestRun : Finset E × ℕ :=
  let ans := valueRun o (TieBreaking.length D i b d l) U (toll b d w)
  (recover g D i b T vs es ans.1.toNat,ans.2)

theorem forestRun_correct (hD : ExecutableRestoreV8.Acyclic g D)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (hi : Numbering D i b) (hd : 0 < d)
    (grid : ∀ H : Finset E, ∃ s : ℕ, (d : ℚ) * score g l U w H = s)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hl : ∀ e, 0 ≤ l e)
    (hw : ∀ C ∈ U, 0 ≤ w C)
    (hf : Contraction.FreeInterior g U (ExecutableRestoreV8.indicator D))
    (hl0 : ∀ e ∈ D, l e = 0) :
    let a := forestRun o D i b d l U w vs es
    Best g T l U w a.1 ∧ Model.Minimal g T a.1 ∧ a.2 = count U E (toll b d w) := by
  have hp := length_nonneg (D := D) hl i b d
  have hq : ∀ C ∈ U, 0 ≤ toll b d w C := fun C hC => toll_nonneg (hw C hC) b d
  obtain ⟨J,hb,hm⟩ := optimal_join (o.correct _ hp).1 hp hq
  obtain ⟨s,hs⟩ := grid J
  have hval := score_pert_grid g D i b d l U w J s hs
  have hrun := valueRun_correct o hq lam ht hp (free_inside hf hl0 i b d) hb hval
  simp only [forestRun,hrun,Int.toNat_natCast,recover_eq g D i b T vs es hD hv he hi hb.1 s]
  exact ⟨best_original g D i b d l U w hd hi grid hb,hm,trivial⟩

end PCTSP.ProjectedBoxV12
