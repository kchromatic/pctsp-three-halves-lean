module

public import Uniform.Frontier.HomDecisionMath
public import Uniform.Frontier.HomDecisionMatrix
public import Uniform.Frontier.Outer

@[expose] public section


/-!
Test feasibility of the normalized, nonnegative left kernel of a signed
integer matrix. Gordan's alternative gives a strict separator exactly
when no such kernel vector exists.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

def test : Data → Bool := Bool.not ∘ ((fun p : Cslib.LinearAlgebra.RatTable × ℕ =>
  Outer.run p.1 p.2) ∘ fun z => (matrix z,budget z))

theorem test_time : ComputableInPolyTime test dataEnc encBool :=
  bool_not.comp (Outer.run_time.comp (matrix_time.prod budget_time))

theorem test_spec : Decides test := by
  intro I J _ _ _ cols rows M hc mc hr mr
  obtain ⟨e,f,hm⟩ := matrix_spec cols rows M hc mc hr mr
  have hs : Rescale.strict M ↔ ¬ ∃ x, Normal M x := by
    rw [normal_iff]
    exact ⟨fun ⟨v,hv⟩ => Alternative.excludes M v hv,Alternative.strict M⟩
  let : NeZero (matrix (encode cols rows M)).numRows :=
    ⟨Fin.pos_iff_nonempty.mpr (Nonempty.map e.symm inferInstance) |>.ne'⟩
  have hit := Outer.run_iff_strict_of_equiv (matrix (encode cols rows M))
    M e f hm (budget (encode cols rows M)) (by
      rw [budget_spec cols rows M hc mc hr mr]
      rintro ⟨v,hv⟩
      exact Alternative.Margin.quantitative (width_spec cols rows M mc mr) v hv)
  rw [test,Function.comp_apply,Function.comp_apply,Bool.not_eq_true',← Bool.not_eq_true,hit,hs,not_not]

#print axioms test_spec
#print axioms test_time
end WTAP.Frontier.Hom
