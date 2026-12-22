module

public import Uniform.Frontier.HomCore
public import Uniform.Frontier.DecisionInput
public import Uniform.Frontier.ProjectionTime
public import Uniform.Frontier.Alternative

@[expose] public section


/-!
The strict alternative has one inequality per variable. Transpose the
equation lists into this order, preserving signed entries. Only their
maximum binary width and the two dimensions enter the unary iteration
budget.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable

def matrix (z : Data) : RatTable :=
  ⟨z.1,z.2.length,(List.range z.1).map fun i =>
    z.2.map fun t => (t.getD i 0 : ℚ)⟩

def width (z : Data) : ℕ := ((z.2.flatten.map Int.natAbs).foldl max 0).size

def budget (z : Data) : ℕ :=
  (z.1 + 1) * (width z + (z.2.length + z.2.length + z.1 + 1) + 2)

theorem matrix_time : ComputableInPolyTime matrix dataEnc RatTable.enc := by
  unfold dataEnc
  polytime [matrix]

theorem width_time : ComputableInPolyTime width dataEnc encUnary := by
  have a := (flatten encIntBin).comp (id' (encIn := dataEnc)).snd'
  exact binary_size.comp (Trimming.maximum_time.comp ((ComputableInPolyTime.map
    intBin_natAbs).comp a))

theorem budget_time : ComputableInPolyTime budget dataEnc encUnary := by
  have z := id' (encIn := dataEnc)
  have m := (length_list (encList encIntBin)).comp z.snd'
  have k := unary_succ.comp (unary_add' (unary_add' m m) z.fst')
  exact unary_mul' (unary_succ.comp z.fst') (unary_add' (unary_add' width_time k) (const 2))

variable {I J : Type} (cols : List I) (rows : List J)
  (M : I → J → ℤ) (hc : cols.Nodup) (mc : ∀ i, i ∈ cols)
  (hr : rows.Nodup) (mr : ∀ j, j ∈ rows)

include hc mc hr mr in
theorem matrix_spec :
    ∃ (e : Fin (matrix (encode cols rows M)).numRows ≃ I)
      (f : Fin (matrix (encode cols rows M)).numCols ≃ J), ∀ i j,
      (matrix (encode cols rows M)).toMatrix i j = (M (e i) (f j) : ℚ) := by
  let raw := (matrix (encode cols rows M)).rows
  change ∃ (e : Fin cols.length ≃ I)
      (f : Fin (rows.map (fun j => cols.map (fun i => M i j))).length ≃ J), ∀ i j,
      (raw.getD i.val []).getD j.val 0 = (M (e i) (f j) : ℚ)
  rw [List.length_map]
  refine ⟨Decision.enumeration cols hc mc,Decision.enumeration rows hr mr,?_⟩
  intro i j
  simp only [raw,matrix,encode,Projection.read_map,List.map_map,Function.comp_def]
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map,
      List.getD_eq_getElem _ _ (by simp),List.getElem_map]
  rfl

include mc mr in
theorem width_spec (i : I) (j : J) : (M i j).natAbs ≤ 2 ^ width (encode cols rows M) := by
  let xs := (encode cols rows M).2.flatten.map Int.natAbs
  have h : (M i j).natAbs ∈ xs := by
    refine List.mem_map_of_mem (List.mem_flatten.mpr ?_)
    exact ⟨_,List.mem_map_of_mem (mr j),List.mem_map_of_mem (mc i)⟩
  have b : (M i j).natAbs ≤ xs.foldl max 0 := by
    rw [List.foldl_max_eq_max (List.ne_nil_of_mem h)]
    exact (List.le_max_of_mem h).trans (le_max_right _ _)
  exact b.trans (Nat.size_le.mp (le_refl (xs.foldl max 0).size)).le

include hc mc hr mr in
theorem budget_spec [Fintype I] [Fintype J] :
    budget (encode cols rows M) = Alternative.Margin.exponent (Alternative.Margin.Aux I J) I
      (width (encode cols rows M)) := by
  have hi : cols.length = Fintype.card I := by
    simpa using Fintype.card_congr (Decision.enumeration cols hc mc)
  have hj : rows.length = Fintype.card J := by
    simpa using Fintype.card_congr (Decision.enumeration rows hr mr)
  unfold budget
  simp only [Alternative.Margin.exponent,Alternative.Margin.width,Alternative.Margin.Aux,
    Fintype.card_option,Fintype.card_sum,encode,List.length_map,hi,hj]

#print axioms matrix_spec
#print axioms budget_spec
#print axioms matrix_time
#print axioms budget_time
end WTAP.Frontier.Hom
