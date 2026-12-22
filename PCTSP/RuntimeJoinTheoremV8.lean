module

public import PCTSP.RuntimeJoinInputSpecV8

@[expose] public section

namespace PCTSP.RuntimeJoinInput
open Turing.MultiTapeTM WTAP.Frontier.Flow WTAP.Frontier.ParityCut PCTSP.Model

/-- A single uniform algorithm works for all encoded rational odd-cut
cover inputs; the kernel-bound constants are fixed by the library, not
chosen separately for each graph. -/
theorem polynomial_join :
    ∃ algorithm : Input → Mask,
      ComputableInPolyTime algorithm inputEnc maskEnc ∧
      ∀ {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
        (g : Graph V E) (T : Finset V) (ht : Even T.card)
        (v : V ≃ Fin n) (k : E ≃ Fin m) (c z : E → ℚ),
        (∀ e, 0 ≤ c e) → EJ.Feas g T z →
        ∃ J : Finset E, algorithm (packed g T ht v k c z) = mask k J ∧
          Join g T J ∧ cost c (ind J) ≤ cost c z := by
  obtain ⟨K⟩ := WTAP.Frontier.Active.kernelBound_exists
  exact ⟨join K,join_time K,fun g T ht v k c z hc hz => join_spec g T ht v k K c z hc hz⟩

#print axioms polynomial_join
end PCTSP.RuntimeJoinInput
