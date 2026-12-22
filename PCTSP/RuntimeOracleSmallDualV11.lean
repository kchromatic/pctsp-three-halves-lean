module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming

@[expose] public section

/-!
A denominator bound for attained optimum values of integer inequalities.
The number of constraints may be exponential. Applying the standard
small-primal-solution theorem with one slack per constraint would give
the wrong dependence on that number. Instead, use LP duality followed by
a bounded sparse solution of a dual system restricted to the tight rows.
-/
namespace PCTSP.RuntimeOracleLP
open Finset Matrix
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def dualDenBound (n B : ℕ) : ℕ :=
  Nat.factorial (n+1) * ((n+1)*(B+1)^2+1)^(n+1)

theorem integer_optimum_smallDen {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (b : I → ℤ) (c : J → ℤ) (B : ℕ)
    (hA : ∀ i j, |A i j| ≤ B) (hc : ∀ j, |c j| ≤ B)
    (hne : ∃ (x : J → ℚ), A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (b i : ℚ))
    (hbound : BddAbove (((fun j => (c j : ℚ)) ⬝ᵥ ·) ''
      {x : J → ℚ | A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (b i : ℚ)})) :
    ∃ (x : J → ℚ) (d : ℤ) (p : I → ℤ),
      A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ (fun i => (b i : ℚ)) ∧
      (∀ z : J → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ z ≤ (fun i => (b i : ℚ)) →
        (fun j => (c j : ℚ)) ⬝ᵥ z ≤ (fun j => (c j : ℚ)) ⬝ᵥ x) ∧
      0 < d ∧ d ≤ dualDenBound (Fintype.card J) B ∧
      0 ≤ p ∧ p ᵥ* A = d • c ∧
      #{i | p i ≠ 0} ≤ Fintype.card J + 1 ∧
      (∀ i, p i ≤ dualDenBound (Fintype.card J) B) ∧
      (fun j => (c j : ℚ)) ⬝ᵥ x = ((p ⬝ᵥ b : ℤ) : ℚ) / (d : ℚ) := by
  classical
  let Aq := A.map (Int.cast : ℤ → ℚ)
  let bq := fun i => (b i : ℚ)
  let cq := fun j => (c j : ℚ)
  obtain ⟨x,y,hx,hy,hyA,heq⟩ := Matrix.exists_dual_eq_of_bddAbove Aq bq cq hne hbound
  have tight := (Matrix.dotProduct_eq_dotProduct_iff_of_mulVec_le hx hy hyA).mp heq.symm
  -- Append one indicator row so the new nonnegative vector is supported
  -- only on the already tight inequalities. The number of rows is n+1.
  let M : Matrix (J ⊕ Unit) I ℤ := Matrix.of fun r i =>
    Sum.elim (fun j => A i j) (fun _ => if (Aq *ᵥ x) i = bq i then 0 else 1) r
  let v : J ⊕ Unit → ℤ := Sum.elim c 0
  have hM : ∀ r i, |M r i| ≤ (B+1 : ℕ) := by
    intro r i
    cases r with
    | inl j =>
      simp only [M,Matrix.of_apply,Sum.elim_inl]
      exact (hA i j).trans (by push_cast; linarith)
    | inr _ =>
      simp only [M,Matrix.of_apply,Sum.elim_inr]
      split <;> simp <;> positivity
  have hv : ∀ r, |v r| ≤ (B+1 : ℕ) := by
    intro r
    cases r with
    | inl j => exact (hc j).trans (by push_cast; linarith)
    | inr _ => simp [v]; positivity
  have hMy : M.map (Int.cast : ℤ → ℚ) *ᵥ y = fun r => (v r : ℚ) := by
    funext r
    cases r with
    | inl j =>
      simpa [M,v,Matrix.mulVec,Matrix.vecMul,dotProduct,Aq,mul_comm,cq]
        using congrFun hyA j
    | inr _ =>
      simp only [M,v,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
        Sum.elim_inr,Pi.zero_apply,Int.cast_zero]
      exact sum_eq_zero fun i _ => by
        rcases tight i with hi|hi
        · simp [hi]
        · have hh : ∑ j, Aq i j * x j = bq i := hi
          simp [hh]
  obtain ⟨d,p,hd,hp,hMp,hcard,hdN,hpN⟩ :=
    Matrix.exists_int_nonneg_mulVec_eq_card_support_le hM hv hy hMy
  have hpA : p ᵥ* A = d • c := by
    funext j
    simpa [M,v,Matrix.mulVec,Matrix.vecMul,dotProduct,mul_comm]
      using congrFun hMp (.inl j)
  have hzero : (∑ i, (if (Aq *ᵥ x) i = bq i then (0 : ℤ) else 1) * p i) = 0 := by
    simpa [M,v,Matrix.mulVec,dotProduct] using congrFun hMp (.inr ())
  have htight : ∀ i, p i = 0 ∨ (Aq *ᵥ x) i = bq i := by
    intro i
    by_cases hi : (Aq *ᵥ x) i = bq i
    · exact Or.inr hi
    · left
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (by split <;> norm_num) (hp j))).mp hzero i (mem_univ i)
      simpa [hi] using hz
  let y' : I → ℚ := fun i => (p i : ℚ)/(d : ℚ)
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hy' : 0 ≤ y' := fun i => div_nonneg (by exact_mod_cast hp i) hdq.le
  have hy'A : y' ᵥ* Aq = cq := by
    funext j
    have hh := congrFun hpA j
    have he : (∑ i, (p i : ℚ) * (A i j : ℚ)) = (d : ℚ) * c j := by
      exact_mod_cast hh
    simp only [Matrix.vecMul,dotProduct,y',Aq,Matrix.map_apply,cq]
    calc
      _ = (∑ i, (p i : ℚ) * (A i j : ℚ))/(d : ℚ) := by
        rw [div_eq_mul_inv,Finset.sum_mul]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [he,mul_comm (d : ℚ),mul_div_cancel_right₀ _ hdq.ne']
  have hv' : cq ⬝ᵥ x = y' ⬝ᵥ bq :=
    (Matrix.dotProduct_eq_dotProduct_iff_of_mulVec_le hx hy' hy'A).mpr
      (fun i => (htight i).imp (fun he => by simp [y',he]) id)
  have hresult : cq ⬝ᵥ x = ((p ⬝ᵥ b : ℤ) : ℚ) / (d : ℚ) := by
    rw [hv']
    simp only [y',bq,dotProduct,Int.cast_sum,Int.cast_mul]
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  simp only [Fintype.card_sum,Fintype.card_unit] at hcard hdN hpN
  unfold dualDenBound
  exact ⟨x,d,p,hx,fun z hz => heq ▸ Matrix.dotProduct_le_dotProduct_of_mulVec_le hz hy hyA,
    hd,hdN,hp,hpA,hcard,hpN,hresult⟩

#print axioms integer_optimum_smallDen
end PCTSP.RuntimeOracleLP
