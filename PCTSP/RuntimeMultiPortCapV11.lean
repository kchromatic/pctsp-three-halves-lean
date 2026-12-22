module

public import PCTSP.RuntimeQuotaLoopV11

@[expose] public section

/-! Clamping positive even quotas to a polynomial unary width is sound
for admissible interpolation vectors. -/
namespace PCTSP.RuntimeMultiPortCap
open Finset Model Interpolation WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option linter.unusedSectionVars false

def clip (m q : ℕ) := min q (2*(m+1))

theorem count_range (N q : ℕ) :
    ((List.range N).filter (fun (i : ℕ) => decide ((i : ℚ) < (q : ℚ)))).length = min q N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : N < q
    · have hq : (N : ℚ) < (q : ℚ) := by exact_mod_cast h
      simp [h,min_eq_right h.le,min_eq_right (by omega : N+1 ≤ q)]
    · have hq : ¬ (N : ℚ) < (q : ℚ) := by exact_mod_cast h
      simp [h,not_lt.mp h,min_eq_left (by omega : q ≤ N),min_eq_left (by omega : q ≤ N+1)]

theorem positive {m q : ℕ} (h : 0 < q) : 0 < clip m q := by
  exact lt_min h (by omega)

theorem even {m q : ℕ} (h : Even q) : Even (clip m q) := by
  unfold clip
  by_cases hq : q ≤ 2*(m+1)
  · simpa [min_eq_left hq]
  · rw [min_eq_right (by omega : 2*(m+1) ≤ q)]
    exact ⟨m+1,by omega⟩

theorem upper (m q : ℕ) : clip m q ≤ 2*(m+1) := min_le_right _ _
theorem lower (m q : ℕ) : clip m q ≤ q := min_le_left _ _

theorem preserves_cap {V E : Type} [DecidableEq V] [Fintype E]
    (g : Graph V E) (x : E → ℚ) (C : Finset V) (q : ℕ)
    (hx : ∀ e, x e ≤ 1) (hq : mass x (g.cut C) ≤ q) :
    mass x (g.cut C) ≤ clip (Fintype.card E) q := by
  unfold clip
  rw [Nat.cast_min]
  apply le_min hq
  have hs : mass x (g.cut C) ≤ ((g.cut C).card : ℚ) := by
    unfold mass
    simpa using sum_le_sum (s := g.cut C) (fun e _ => hx e)
  have hc : (g.cut C).card ≤ Fintype.card E := card_le_univ _
  have hc' : ((g.cut C).card : ℚ) ≤ Fintype.card E := by exact_mod_cast hc
  push_cast
  linarith

#print axioms count_range
#print axioms preserves_cap
end PCTSP.RuntimeMultiPortCap
