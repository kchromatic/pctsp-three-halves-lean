module

public import Uniform.Frontier.Release

@[expose] public section


/-!
Interface to the part of the controller that still has to be implemented.
All semantic witnesses here are propositions about the generator output.
The composed machine receives only the raw instance.
-/
namespace WTAP.Frontier
open WTAP.Time Turing.MultiTapeTM

abbrev Payload := List ℕ × Tape
abbrev payloadEnc := encProd (encList encUnary) encBits

/-- The parent list and the piece-law tape suffice. There is no assumption
on the support size, output ordering, or denominator after projection. -/
def Terminal (I : Input) (β : ℝ) (x : Payload) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (lab : Fin (Fintype.card X) ≃ X)
    (f : X → Fin I.l) (D : Law X) (d : ℕ),
    x.1 = Codec.parents lab f ∧ Packed lab D d x.2 ∧
    (∀ s, 0 < (D.project f).p s → Undirected.Augments I.T I.ends s) ∧
    (∀ j, (D.project f).marg j ≤ β * (I.r j : ℝ))

def rounded (generate : Tape → Payload) (x : Tape) := Codec.finalize (x,generate x)

/-- A sufficient objective for U3–U5, stated in the same bit model as
compression. The hypothesis on generate remains an implementation task. -/
theorem rounding_of_generator (β : ℝ) (generate : Tape → Payload)
    (time : ComputableInPolyTime generate encBits payloadEnc)
    (correct : ∀ I : Input, Terminal I β (generate I.raw)) :
    ComputableInPolyTime (rounded generate) encBits encBits ∧
    ∀ I : Input, Good I β (rounded generate I.raw) := by
  refine ⟨Codec.finalize_time.comp (ComputableInPolyTime.id'.prod time),?_⟩
  intro I
  obtain ⟨X,fin,lab,f,D,d,eq,p,aug,bound⟩ := correct I
  have pair : generate I.raw = (Codec.parents lab f,(generate I.raw).2) := Prod.ext eq rfl
  unfold rounded
  rw [pair]
  exact Codec.finalize_good I β f p aug bound

#print axioms rounding_of_generator
end WTAP.Frontier
