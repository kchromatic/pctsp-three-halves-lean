module

public import PCTSP.ProjectedLatticeV12
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Appendix B of Paper-Alternative. Compute the least dyadic initial
bound and cover empty families by one ordinary minimum join. -/
namespace PCTSP.ProjectedBoxV12
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
variable {l : E → ℚ} {w : Finset V → ℚ}

/-- The least k ≥ 0 with x ≤ 2^k. -/
def exponent (x : ℚ) : ℕ := (⌈x⌉.toNat - 1).size

theorem exponent_le (x : ℚ) (k : ℕ) : exponent x ≤ k ↔ x ≤ (2:ℚ)^k := by
  have he : x ≤ (2:ℚ)^k ↔ ⌈x⌉ ≤ (2:ℤ)^k := by rw [Int.ceil_le]; push_cast; rfl
  rw [exponent, Nat.size_le, he]
  rw [show (2:ℤ)^k = ((2^k:ℕ):ℤ) by norm_cast]
  have hp := Nat.two_pow_pos k
  omega

def power (U : Finset (Finset V)) (E : Type) [Fintype E] (w : Finset V → ℚ) : ℕ :=
  exponent (Fintype.card E * ∑ C ∈ U, w C)

def valueRun (o : OrdinaryOracle g T) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) : ℤ × ℕ :=
  if U = ∅ then (⌈cost l (ind (o.solve l))⌉,1) else
  let k := power U E w
  let a := outerRun o l U w ((2:ℚ)^k) (k+1)
  (⌈affine g l U a.p (ind a.J)⌉,a.calls)

def count (U : Finset (Finset V)) (E : Type) [Fintype E] (w : Finset V → ℚ) : ℕ :=
  if U = ∅ then 1 else (power U E w + 1) * N U E

theorem valueRun_correct (o : OrdinaryOracle g T)
    (hw : ∀ C ∈ U, 0 ≤ w C)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hl : ∀ e, 0 ≤ l e)
    (hf : Contraction.FreeInterior g U l)
    {q : ℕ} {J : Finset E} (hb : Best g T l U w J)
    (hv : score g l U w J = q) :
    valueRun o l U w = ((q:ℤ),count U E w) := by
  by_cases hu : U = ∅
  · subst U
    obtain ⟨hj,hm⟩ := o.correct l hl
    have he := le_antisymm (hb.2 _ hj) (by simpa [score] using hm _ hb.1)
    rw [he] at hv
    simp only [score,sum_empty,add_zero] at hv
    simp [valueRun,count,hv]
  · have hi : (Fintype.card E : ℚ) * ∑ C ∈ U, w C ≤ (2:ℚ)^(power U E w) :=
      (exponent_le _ _).mp le_rfl
    have hv' : score g l U w J = ((q:ℤ):ℚ) := by simpa using hv
    have hm : ∀ H, Join g T H → ((q:ℤ):ℚ) ≤ score g l U w H := by
      rw [← hv']
      exact hb.2
    have h := solveValue_correct o _ (card_pos.mpr (ne_empty_iff_nonempty.mp hu))
      hi hw lam ht hl hf hb.1 hm hv'
    simp only [valueRun,count,ite_eq_right hu]
    exact Prod.ext h.1 h.2

end PCTSP.ProjectedBoxV12
