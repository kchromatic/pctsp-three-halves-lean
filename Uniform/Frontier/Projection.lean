module

public import Uniform.Frontier.Pivot

@[expose] public section


/-!
Project onto the column space of a rational matrix. Normal equations
always have a solution, even in rank-deficient or empty dimensions.
Only the projected vector must be unique. This is the projection
characterized by the two conclusions of Time.Rescale.ps.
-/
namespace WTAP.Frontier.Projection
open Cslib.LinearAlgebra Matrix

theorem normal_exists {J K : Type} [Fintype J] [Fintype K] (A : Matrix J K ℚ) (z : J → ℚ) :
    ∃ x, (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ z := by
  have eq : LinearMap.range (Aᵀ * A).mulVecLin = LinearMap.range Aᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [finrank_range_mulVecLin,finrank_range_mulVecLin,rank_transpose,rank_transpose_mul_self]
  have h : Aᵀ *ᵥ z ∈ LinearMap.range (Aᵀ * A).mulVecLin := eq.symm ▸
    (show Aᵀ *ᵥ z ∈ LinearMap.range Aᵀ.mulVecLin from ⟨z,rfl⟩)
  exact h

theorem unique {J K : Type} [Fintype J] [Fintype K] (A : Matrix J K ℚ) {x y : K → ℚ}
    (h : (Aᵀ * A) *ᵥ x = (Aᵀ * A) *ᵥ y) : A *ᵥ x = A *ᵥ y := by
  have hker : x - y ∈ LinearMap.ker (Aᵀ * A).mulVecLin := by
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,h,sub_self]
  rwa [ker_mulVecLin_transpose_mul_self,LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,
    sub_eq_zero] at hker

def sum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
def get (z : List ℚ) (i : ℕ) := z.getD i 0
def gram (A : RatTable) (i j : ℕ) :=
  sum A.numRows fun k => A.entry k i * A.entry k j
def normal (A : RatTable) (z : List ℚ) : LinearSystemInput :=
  ⟨⟨A.numCols,A.numCols,(List.range A.numCols).map fun i =>
    (List.range A.numCols).map (gram A i)⟩,
   (List.range A.numCols).map fun i => sum A.numRows fun k => A.entry k i * get z k⟩
def coeff (A : RatTable) (z : List ℚ) :=
  (ratSolve (normal A z)).solution.getD []
def project (A : RatTable) (z : List ℚ) :=
  let v := coeff A z
  (List.range A.numRows).map fun i => sum A.numCols fun j => A.entry i j * get v j

theorem read_map {α : Type} {n : ℕ} (f : ℕ → α) (a : α) (i : Fin n) :
    ((List.range n).map f).getD i.val a = f i.val := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_range]

theorem sum_eq (n : ℕ) (f : ℕ → ℚ) : sum n f = ∑ j : Fin n, f j.val := by
  rw [sum,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range]

variable (A : RatTable) (z : List ℚ)
def vec (z : List ℚ) (n : ℕ) := fun i : Fin n => get z i.val

theorem gram_eq : (normal A z).matrix.toMatrix = A.toMatrixᵀ * A.toMatrix := by
  ext i j
  simp only [normal,Cslib.RowTable.toMatrix,Cslib.RowTable.entry,
    read_map,gram,sum_eq]
  rfl

theorem rhs_eq : vec (normal A z).rhs A.numCols = A.toMatrixᵀ *ᵥ vec z A.numRows := by
  funext i
  simp only [normal,vec,get,read_map,sum_eq,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  rfl

theorem coeff_spec : (A.toMatrixᵀ * A.toMatrix) *ᵥ vec (coeff A z) A.numCols =
    A.toMatrixᵀ *ᵥ vec z A.numRows := by
  have sol := ratSolve_spec (normal A z)
  have ex : ∃ v, (normal A z).matrix.toMatrix *ᵥ v = vec (normal A z).rhs A.numCols := by
    rw [gram_eq,rhs_eq]
    exact normal_exists _ _
  rw [← gram_eq A z,← rhs_eq]
  unfold coeff
  cases h : (ratSolve (normal A z)).solution with
  | none => exact (sol.2.mp h ex).elim
  | some v => exact (sol.1 v h).2

theorem project_eq : vec (project A z) A.numRows =
    A.toMatrix *ᵥ vec (coeff A z) A.numCols := by
  funext i
  simp only [vec,project,get,read_map,sum_eq,Matrix.mulVec,dotProduct]
  rfl

theorem project_spec :
    (∃ x, vec (project A z) A.numRows = A.toMatrix *ᵥ x) ∧
    A.toMatrixᵀ *ᵥ (vec z A.numRows - vec (project A z) A.numRows) = 0 := by
  rw [project_eq]
  refine ⟨⟨_,rfl⟩,?_⟩
  rw [mulVec_sub,mulVec_mulVec,coeff_spec,sub_self]

/-- Equality with any projection satisfying the two sum identities
in Time.Rescale.ps. No side condition on the rank is needed. -/
theorem eq_of_spec (y : Fin A.numRows → ℚ)
    (hy : ∃ v : Fin A.numCols → ℚ, ∀ i, y i = ∑ j, A.toMatrix i j * v j)
    (ho : ∀ j, ∑ i, (vec z A.numRows i - y i) * A.toMatrix i j = 0) :
    vec (project A z) A.numRows = y := by
  obtain ⟨v,hv⟩ := hy
  have he : y = A.toMatrix *ᵥ v := funext hv
  have h : A.toMatrixᵀ *ᵥ (vec z A.numRows - y) = 0 := by
    rw [mulVec_transpose]
    exact funext ho
  rw [he,mulVec_sub,mulVec_mulVec,sub_eq_zero] at h
  rw [project_eq,he]
  exact unique _ ((coeff_spec A z).trans h)

#print axioms project_spec
#print axioms eq_of_spec
end WTAP.Frontier.Projection
