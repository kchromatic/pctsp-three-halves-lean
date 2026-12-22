module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import Uniform.Frontier.Grid

@[expose] public section

/-!
Clear the common denominator of CSLib's computed kernel vector.
The direction depends only on the active coefficient matrix, so a
polynomial in the matrix encoding bounds its bit length independently
of the current point. This replaces the replicated binary columns in
Time.DecompDirection.
-/
namespace WTAP.Frontier.Active
open Turing.MultiTapeTM ComputableInPolyTime Cslib.LinearAlgebra

def clear (qs : List ℚ) : List ℤ := qs.map fun q => ((scale qs : ℚ) * q).num

def kernel (M : RatTable) := clear (direction M)

theorem clear_time :
    ComputableInPolyTime clear (encList encRat) (encList encIntBin) := by
  have d : ComputableInPolyTime scale (encList encRat) encNat :=
    binary_prod.comp (.map rat_den)
  exact mapWithInput (f := fun qs q => ((scale qs : ℚ) * q).num) id'
    (rat_num.comp (rat_mul.comp ((rat_natCast.comp (d.comp (fst _ _))).prod (snd _ _))))

theorem kernel_time : ComputableInPolyTime kernel RatTable.enc (encList encIntBin) :=
  clear_time.comp direction_time

theorem clear_get (qs : List ℚ) (i : ℕ) :
    ((clear qs).getD i 0 : ℚ) = (scale qs : ℚ) * qs.getD i 0 := by
  obtain ⟨z,hz⟩ := (scale_spec qs).2.2.entry i
  have eq := List.getD_map qs 0 (n := i) (fun q => ((scale qs : ℚ) * q).num)
  simp only [mul_zero,Rat.num_zero] at eq
  rw [clear,eq,hz,Rat.num_intCast]

def vector (M : RatTable) (j : Fin M.numCols) : ℤ := (kernel M).getD j.val 0

theorem kernel_spec (M : RatTable) (hw : M.numRows < M.numCols) :
    (∃ i, vector M i ≠ 0) ∧
    ∀ i, ∑ j, M.toMatrix i j * (vector M j : ℚ) = 0 := by
  obtain ⟨hn,hz⟩ := direction_spec M hw
  have eq (j : Fin M.numCols) :
      (vector M j : ℚ) = (scale (direction M) : ℚ) * vec M j :=
    clear_get _ _
  constructor
  · by_contra! h
    apply hn
    funext j
    have hh := eq j
    rw [h,Int.cast_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (Nat.cast_pos.mpr (scale_spec _).1).ne'
  · intro i
    have h : ∑ j, M.toMatrix i j * vec M j = 0 := congrFun hz i
    simp only [eq,mul_left_comm (M.toMatrix i _),← Finset.mul_sum,h,mul_zero]

/-- Fixed constants for all matrices. No oracle or advice depending on
a particular local system is needed. -/
structure KernelBound where
  c : ℕ
  d : ℕ
  bound : ∀ M, (encList encIntBin (kernel M)).length ≤ c * ((RatTable.enc M).length + 1)^d

theorem kernelBound_exists : Nonempty KernelBound := by
  obtain ⟨c,d,h⟩ := kernel_time.polyBounded_length.exists_le
  exact ⟨c,d,h⟩

def width (K : KernelBound) (B : ℕ) := K.c * (B+1)^K.d

theorem vector_bound (K : KernelBound) (M : RatTable) {B : ℕ}
    (hm : (RatTable.enc M).length ≤ B) (j : Fin M.numCols) :
    (vector M j).natAbs ≤ 2 ^ width K B := by
  by_cases hj : j.val < (kernel M).length
  · have h : vector M j ∈ kernel M := by
      rw [vector,List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem _
    have len := length_le_encList_of_mem encIntBin h
    rw [length_encIntBin] at len
    refine (Nat.size_le.mp ?_).le
    exact (Nat.le_of_succ_le len).trans ((K.bound M).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hm) _)))
  · rw [vector,List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

#print axioms kernel_time
#print axioms kernel_spec
#print axioms vector_bound
end WTAP.Frontier.Active
