module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Uniform.Frontier.FeasibleSpec

@[expose] public section


/-!
# A homogeneous alternative for explicit binary feasibility

We adjoin the negative integer right side to the columns and map
identically zero columns to a spare coordinate. The extra coordinate
allows strict inequalities on every index, without assuming that
the chosen LP column set has no unused column.
-/

namespace WTAP.Time.Alternative
open Finset Schedule

variable {I J : Type} [Fintype I] [Fintype J]

section General
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A nonzero nonnegative vector in the left kernel. -/
def Witness (M : X → Y → ℤ) (x : X → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∃ i, 0 < x i) ∧
  ∀ j, ∑ i, (M i j : ℝ) * x i = 0

theorem excludes (M : X → Y → ℤ) (v : Y → ℝ)
    (hv : ∀ i, 0 < ∑ j, (M i j : ℝ) * v j) :
    ¬ ∃ x, Witness M x := by
  rintro ⟨x,hn,⟨a,ha⟩,hz⟩
  have hp : 0 < ∑ i, (∑ j, (M i j : ℝ) * v j) * x i :=
    sum_pos' (fun i _ => mul_nonneg (hv i).le (hn i))
      ⟨a,mem_univ _,mul_pos (hv a) ha⟩
  have h (i : X) (j : Y) : (M i j : ℝ) * v j * x i = (M i j : ℝ) * x i * v j :=
    mul_right_comm _ _ _
  simp only [sum_mul,h] at hp
  rw [sum_comm] at hp
  simp only [← sum_mul,hz,zero_mul,sum_const_zero,lt_self_iff_false] at hp

omit [Fintype Y] in
theorem witness_of_hull (M : X → Y → ℤ)
    (hh : (0 : Y → ℝ) ∈ convexHull ℝ (Set.range (fun i j => (M i j : ℝ)))) :
    ∃ x, Witness M x := by
  classical
  obtain ⟨K,fK,w,a,hn,hs,hr,he⟩ := mem_convexHull_iff_exists_fintype.mp hh
  choose π hπ using (show ∀ k, ∃ i, (fun j => (M i j : ℝ)) = a k from hr)
  let x (i : X) := ∑ k, if π k = i then w k else 0
  have hx (i : X) : 0 ≤ x i := sum_nonneg fun k _ => by split <;> simp [hn]
  have hsum : ∑ i, x i = 1 := by
    unfold x
    rw [sum_comm]
    simpa using hs
  refine ⟨x,hx,?_,fun j => ?_⟩
  · obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    exact ⟨i,lt_of_le_of_ne (hx i) hi.symm⟩
  · have hu := congrFun he j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hu
    unfold x
    simp only [mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true]
    apply Eq.trans _ hu
    exact sum_congr rfl fun k _ => by rw [← hπ k,mul_comm]

/-- Finite-dimensional strict alternative by geometric separation. -/
theorem strict (M : X → Y → ℤ) (h : ¬ ∃ x, Witness M x) :
    ∃ v : Y → ℝ, ∀ i, 0 < ∑ j, (M i j : ℝ) * v j := by
  classical
  let z (i : X) (j : Y) := (M i j : ℝ)
  have hn : (0 : Y → ℝ) ∉ convexHull ℝ (Set.range z) :=
    fun ht => h (witness_of_hull M ht)
  obtain ⟨f,r,hr,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.finite_range z).isClosed_convexHull ℝ) hn
  rw [map_zero] at hr
  let e (j k : Y) : ℝ := if j = k then 1 else 0
  refine ⟨fun j => f (e j),fun i => ?_⟩
  have he : ∑ j, z i j • e j = z i := by
    ext j
    simp [e]
  have hfi := hr.trans (hf (z i) (subset_convexHull ℝ _ (Set.mem_range_self i)))
  have he' := congrArg f he
  rw [map_sum] at he'
  simp only [map_smul,smul_eq_mul,z] at he'
  exact hfi.trans_eq he'.symm

end General


variable (A : System I J)

theorem row_actual (x : Option I → ℝ) (j : J) :
    (∑ i, (matrix A i (some j) : ℝ) * x i) =
    -(A.rhs j : ℝ) * x none + BinarySystem.total A.mat (fun i => x (some i)) j := by
  rw [Fintype.sum_option]
  simp only [matrix,Int.cast_neg,Int.cast_natCast,BinarySystem.total,System.mat]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hij : A.entry i j = true <;> simp [hij]

omit [Fintype I] in
theorem some_one (i : I) : ∃ j, matrix A (some i) j = 1 := by
  by_cases h : ∀ j, A.entry i j = false
  · exact ⟨none,by simp [matrix,h]⟩
  · push Not at h
    obtain ⟨j,hj⟩ := h
    exact ⟨some j,by simp [matrix,Bool.eq_true_of_not_eq_false hj]⟩

omit [Fintype I] in
theorem some_nn (i : I) (j : Option J) : 0 ≤ matrix A (some i) j := by
  cases j <;> simp only [matrix] <;> split <;> decide

/-- The extra coordinate forces all mass on dummy rows to vanish.
Every original column then has a positive entry somewhere in the augmented
matrix. Consequently a nonzero kernel witness must use the right side. -/
theorem rhs_pos (x : Option I → ℝ) (hx : Witness (matrix A) x) : 0 < x none := by
  by_contra! h
  have he := le_antisymm h (hx.1 _)
  obtain ⟨i,hi⟩ := hx.2.1
  cases i with
  | none => exact h.not_gt hi
  | some i =>
    obtain ⟨j,hj⟩ := some_one A i
    have hh := hx.2.2 j
    rw [Fintype.sum_option,he,mul_zero,zero_add] at hh
    have hpos : 0 < ∑ k, (matrix A (some k) j : ℝ) * x (some k) := by
      exact sum_pos' (fun k _ => mul_nonneg (by exact_mod_cast some_nn A k j) (hx.1 _))
        ⟨i,mem_univ _,by simpa [hj] using hi⟩
    exact hpos.ne' hh

theorem witness_iff :
    (∃ x, Witness (matrix A) x) ↔ ∃ x, A.feasible x := by
  have hd : (0:ℝ) < A.den := Nat.cast_pos.mpr A.positive
  constructor
  · rintro ⟨x,hx⟩
    have hp := rhs_pos A x hx
    let a : ℝ := ((A.den:ℝ) * x none)⁻¹
    refine ⟨fun i => a * x (some i),fun i => mul_nonneg
      (inv_nonneg.mpr (mul_nonneg hd.le hp.le)) (hx.1 _),fun j => ?_⟩
    have hh := hx.2.2 (some j)
    rw [row_actual,neg_mul] at hh
    have ht : BinarySystem.total A.mat (fun i => x (some i)) j = A.rhs j * x none := by
      linarith only [hh]
    rw [BinarySystem.total_scale A.mat (fun i => x (some i)),ht]
    unfold a
    field_simp
  · rintro ⟨x,hn,hx⟩
    let y : Option I → ℝ
      | none => 1
      | some i => if ∀ j, A.entry i j = false then 0 else A.den * x i
    refine ⟨y,?_,⟨none,zero_lt_one⟩,?_⟩
    · rintro (_|i)
      · exact zero_le_one
      · change 0 ≤ if ∀ j, A.entry i j = false then 0 else (A.den:ℝ) * x i
        split
        · exact le_rfl
        · exact mul_nonneg hd.le (hn _)
    · rintro (_|j)
      · rw [Fintype.sum_option]
        simp only [matrix,Int.cast_zero,zero_mul,zero_add]
        refine sum_eq_zero fun i _ => ?_
        by_cases h : ∀ j, A.entry i j = false <;> simp [h,y]
      · rw [row_actual]
        have ht : BinarySystem.total A.mat (fun i => y (some i)) j =
            BinarySystem.total A.mat (fun i => (A.den:ℝ)*x i) j := by
          unfold BinarySystem.total
          refine sum_congr rfl fun i _ => ?_
          by_cases h : ∀ j, A.entry i j = false
          · simp [System.mat,h,y]
          · by_cases hij : A.entry i j = true <;> simp [System.mat,h,y,hij]
        rw [ht,BinarySystem.total_scale,hx]
        simp [y]

theorem infeasible (v : Option J → ℝ)
    (hv : ∀ i, 0 < ∑ j, (matrix A i j : ℝ) * v j) :
    ¬ ∃ x, A.feasible x :=
  fun h => excludes (matrix A) v hv ((witness_iff A).mpr h)

theorem qualitative (h : ¬ ∃ x, A.feasible x) :
    ∃ v : Option J → ℝ, ∀ i, 0 < ∑ j, (matrix A i j : ℝ) * v j :=
  strict (matrix A) (fun hw => h ((witness_iff A).mp hw))

#print axioms infeasible
#print axioms qualitative

end WTAP.Time.Alternative

