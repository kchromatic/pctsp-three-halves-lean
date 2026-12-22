module

public import PCTSP.IntegerThresholdV12

@[expose] public section

/-! Exact correspondence of the certified native exclusive bound with U+1
in the appendix. -/
namespace PCTSP.RuntimeIntegerThreshold
open RuntimeDiscountedOptimize Finset Model RuntimeGraphOps
set_option linter.unusedSectionVars false

private theorem scale_sum_grid (L : List ℚ) (d : ℕ)
    (h : ∀ q ∈ L, ∃ z : ℤ, (d : ℚ) * q = z) :
    ∃ z : ℤ, (d : ℚ) * L.sum = z := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons q qs ih =>
    obtain ⟨i,hi⟩ := h q (by simp)
    obtain ⟨j,hj⟩ := ih (fun r hr => h r (List.mem_cons_of_mem q hr))
    refine ⟨i+j,?_⟩
    rw [List.sum_cons,mul_add,hi,hj,Int.cast_add]

/-- On nonnegative inputs, the scaled native bound is an exact integer,
and the computed endpoint is one plus that integer. -/
theorem upperInt_exact (params : Params)
    (hl : ∀ q ∈ (weights params).1, 0 ≤ q)
    (hw : ∀ q ∈ (weights params).2, 0 ≤ q) :
    ∃ u : ℕ, (costScale params : ℚ) * bound params = u ∧ upperInt params = u + 1 := by
  have hg := (WTAP.Frontier.scale_spec ((weights params).1 ++ (weights params).2)).2.2
  obtain ⟨i,hi⟩ := scale_sum_grid (weights params).1 (costScale params)
    (fun q hq => hg q (List.mem_append_left _ hq))
  obtain ⟨j,hj⟩ := scale_sum_grid (weights params).2 (costScale params)
    (fun q hq => hg q (List.mem_append_right _ hq))
  let m := params.2.1.2.length
  have he : (costScale params : ℚ) * bound params = (i+(m:ℤ)*j:ℤ) := by
    unfold bound
    rw [mul_add,mul_left_comm,hi]
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,← hj]
  have hpos : (0:ℚ) ≤ (costScale params : ℚ) * bound params := by
    apply mul_nonneg (Nat.cast_nonneg _)
    unfold bound
    exact add_nonneg (List.sum_nonneg hl) (mul_nonneg (Nat.cast_nonneg _) (List.sum_nonneg hw))
  rw [he] at hpos
  have hn : 0 ≤ i + (m : ℤ) * j := by exact_mod_cast hpos
  refine ⟨(i + (m:ℤ)*j).toNat,?_,?_⟩
  · rw [he]
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  · unfold upperInt
    rw [he,Rat.floor_intCast]

variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {n m : ℕ}
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "a" => RuntimeDirection.pack g v k T D U l w

/-- U = ∑ ℓ_scaled + m∑λ_scaled and ρ=1/[4(1+U)],
as stated in the formalization appendix. -/
theorem upperInt_pack_exact (hU : U.Nodup) (hl : ∀ e, 0 ≤ l e)
    (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) :
    ∃ u : ℕ,
      (∑ e, (costScale a : ℚ)*l e) + (Fintype.card E : ℚ) * (∑ C ∈ U.toFinset,(costScale a : ℚ)*w C)
        = (u : ℚ) ∧ upperInt a = u+1 ∧ radius a = 1/(4*(1+(u:ℚ))) := by
  have hl' : ∀ q ∈ (weights a).1, 0 ≤ q := by
    rw [weights_pack]
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact hl (k.symm i)
  have hw' : ∀ q ∈ (weights a).2, 0 ≤ q := by
    rw [weights_pack]
    intro q hq
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hq
    exact hw C (List.mem_toFinset.mpr hC)
  obtain ⟨u,hu,hu'⟩ := upperInt_exact a hl' hw'
  refine ⟨u,?_,hu',?_⟩
  · rw [bound_pack g v k T D U l w hU,mul_add,mul_left_comm,Finset.mul_sum,Finset.mul_sum] at hu
    exact hu
  · simp [radius,hu',add_comm]

#print axioms upperInt_pack_exact
end PCTSP.RuntimeIntegerThreshold
