module

public import Uniform.Frontier.OuterTime
public import Uniform.Frontier.InnerSpec
public import Uniform.Frontier.RescaleSpec

@[expose] public section


/-!
The polynomial-time rescaling test agrees with the mathematical run.
It decides strict feasibility whenever the supplied budget covers the
margin of some witness in the feasible case.
-/
namespace WTAP.Frontier.Outer
open WTAP.Time Cslib.LinearAlgebra

section Indexed
variable (A : RatTable) (M : Rescale.Matrix (Fin A.numRows) (Fin A.numCols))
    [NeZero A.numRows] (h : ∀ i j, A.toMatrix i j = (M i j : ℚ)) (B : ℕ)

include h
theorem run_spec : run A B = (Rescale.run M B).1 :=
  runWith_spec Inner.scan Inner.scan_spec A M h B

theorem run_iff_strict (hm : Rescale.strict M → Rescale.margin M B) :
    run A B = true ↔ Rescale.strict M := by
  rw [run_spec A M h B]
  exact (Rescale.run_spec M B hm).1

end Indexed

variable (A : RatTable) {J K : Type} [Fintype K]
    (M : Rescale.Matrix J K) (e : Fin A.numRows ≃ J) (f : Fin A.numCols ≃ K)

private theorem val_comp (v : K → ℝ) (i : Fin A.numRows) :
    Rescale.val (fun i j => M (e i) (f j)) (v ∘ f) i = Rescale.val M v (e i) :=
  Equiv.sum_comp f (fun k => (M (e i) k : ℝ) * v k)

/-- The scan order may depend on the numbering of rows. The strict
feasibility decision is invariant under relabeling of rows and columns. -/
theorem run_iff_strict_of_equiv [NeZero A.numRows]
    (h : ∀ i j, A.toMatrix i j = (M (e i) (f j) : ℚ))
    (B : ℕ) (hm : Rescale.strict M → Rescale.margin M B) :
    run A B = true ↔ Rescale.strict M := by
  let N := fun i j => M (e i) (f j)
  have hs : Rescale.strict N ↔ Rescale.strict M := by
    constructor
    · rintro ⟨v,hv⟩
      refine ⟨v ∘ f.symm,?_⟩
      intro i
      obtain ⟨i,rfl⟩ := e.surjective i
      rw [← val_comp A M e f]
      simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using hv i
    · rintro ⟨v,hv⟩
      refine ⟨v ∘ f,fun i => ?_⟩
      unfold N
      rw [val_comp A M e f]
      exact hv _
  refine (run_iff_strict A N h B ?_).trans hs
  intro hn
  obtain ⟨v,hv⟩ := hm (hs.mp hn)
  refine ⟨v ∘ f,fun i => ?_⟩
  unfold N
  rw [val_comp A M e f]
  exact hv _

#print axioms run_spec
#print axioms run_iff_strict_of_equiv
end WTAP.Frontier.Outer
