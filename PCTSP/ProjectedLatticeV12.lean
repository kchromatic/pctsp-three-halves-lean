module

public import PCTSP.ProjectedOuterV12

@[expose] public section

namespace PCTSP.ProjectedBoxV12
open Finset Model ProjectedGradientV12 Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
variable {l : E → ℚ} {p c : Finset V → ℚ} {Δ : ℚ}

/-- Every inner-loop price, current and stored best, has the fixed
denominator 2M, provided the phase begins at that lattice and has an
integral gap and integral upper prices. -/
theorem phase_lattice (o : OrdinaryOracle g T) (hr : 0 < U.card)
    (hΔ : ∃ d : ℤ, Δ = d)
    (hc : ∀ C ∈ U, ∃ d : ℤ, c C = d)
    (hp : ∀ C ∈ U, Grid (2*M U E) (p C)) (n : ℕ) :
    (∀ C ∈ U, Grid (2*M U E) ((phaseRun o l U c Δ p n).cur C)) ∧
    (∀ C ∈ U, Grid (2*M U E) ((phaseRun o l U c Δ p n).best C)) := by
  induction n with
  | zero => exact ⟨hp,hp⟩
  | succ n ih =>
    have hcur : ∀ C ∈ U, Grid (2*M U E) ((phaseRun o l U c Δ p (n+1)).cur C) := by
      intro C hC
      obtain ⟨a,ha⟩ := hc C hC
      obtain ⟨d,hd⟩ := hΔ
      obtain ⟨v,hv⟩ := rate_integral (g := g) (phaseRun o l U c Δ p n).curJ C
      obtain ⟨k,hk⟩ := ih.1 C hC
      rw [run_update,hv,ha,hd]
      rw [hd] at hk
      unfold Grid
      push_cast at hk ⊢
      exact update_lattice (M_pos (E := E) hr) hk v
    refine ⟨hcur,?_⟩
    intro C hC
    have hh := hcur C hC
    rw [run_update] at hh
    simp only [phaseRun,phaseStep]
    split
    · exact hh
    · exact ih.2 C hC

/-- Starting with the dyadic bound 2^k, all executed phases have an
integral starting gap, and all stored prices stay on the same lattice. -/
theorem outer_lattice (o : OrdinaryOracle g T) (hr : 0 < U.card)
    (hc : ∀ C ∈ U, ∃ d : ℤ, c C = d) (k n : ℕ) (hn : n ≤ k+1) :
    ∀ C ∈ U, Grid (2*M U E) ((outerRun o l U c ((2:ℚ)^k) n).p C) := by
  induction n with
  | zero => exact fun _ _ => Grid.zero
  | succ n ih =>
    let a := outerRun o l U c ((2:ℚ)^k) n
    have hnk : n ≤ k := by omega
    have hΔ : ∃ d : ℤ, a.gap = d := by
      refine ⟨(2:ℤ)^(k-n),?_⟩
      change (outerRun o l U c ((2:ℚ)^k) n).gap = _
      rw [outer_gap]
      push_cast
      have hh : (2:ℚ)^k = (2:ℚ)^(k-n)*(2:ℚ)^n := by
        rw [← pow_add,Nat.sub_add_cancel hnk]
      rw [hh]
      field_simp
    exact (phase_lattice (l := l) o hr hΔ hc (ih (by omega)) (N U E-1)).2

/-- A price in the integer-capacity box, on the phase lattice, has
an integer numerator at most the cap times 2M. This gives a common
polynomial-bit representation of the prices, in addition to the
exact phase and oracle-call bounds. -/
theorem price_numerator_bound {D L : ℕ} {x : ℚ}
    (hx : Grid D x) (h0 : 0 ≤ x) (hL : x ≤ L) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ (L:ℤ)*D ∧ x*D = k := Grid.encode hx h0 hL

end PCTSP.ProjectedBoxV12

#print axioms PCTSP.ProjectedBoxV12.solveValue_correct
#print axioms PCTSP.ProjectedBoxV12.phase_correct
#print axioms PCTSP.ProjectedBoxV12.outer_lattice
