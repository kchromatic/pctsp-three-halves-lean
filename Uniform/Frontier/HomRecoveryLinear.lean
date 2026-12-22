module

public import Uniform.Frontier.HomCore
public import Uniform.Frontier.LinearField
public import Uniform.Frontier.DecisionInput

@[expose] public section


/-!
Prepend the unit-sum equation to the signed kernel equations and
recover coordinates by rational elimination. The restricted system
has a unique solution even without the sign constraints.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable Cslib.LinearAlgebra.LinearSystemInput Cslib.LinearAlgebra.LinearSolveResult

def system (z : Data) : LinearSystemInput :=
  ⟨⟨z.2.length + 1,z.1,List.replicate z.1 1 :: z.2.map fun row =>
    row.map fun n : ℤ => (n : ℚ)⟩,
    1 :: List.replicate z.2.length 0⟩

def linear (z : Data) : List ℚ := Linear.output (system z)

private theorem system_time : ComputableInPolyTime system dataEnc LinearSystemInput.enc := by
  unfold dataEnc
  polytime [system]

theorem linear_time : ComputableInPolyTime linear dataEnc (encList encRat) := by
  have h := ratSolve_computableInPolyTime.comp system_time
  unfold linear Linear.output
  polytime

open Finset
variable {I J : Type} (cols : List I) (rows : List J) (M : I → J → ℤ)

private def table : LinearSystemInput :=
  ⟨⟨rows.length + 1,cols.length,List.replicate cols.length 1 ::
    rows.map fun j => cols.map fun i => (M i j : ℚ)⟩,
    1 :: List.replicate rows.length 0⟩

private theorem system_eq : system (encode cols rows M) = table cols rows M := by
  simp only [system,encode,table,List.length_map,List.map_map,Function.comp_def]

private theorem unit_entry (i : Fin cols.length) :
    (table cols rows M).matrix.toMatrix (0 : Fin (rows.length + 1)) i = 1 := by
  change (List.replicate cols.length (1 : ℚ)).getD i.val 0 = _
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_replicate]

private theorem entry (j : Fin rows.length) (i : Fin cols.length) :
    (table cols rows M).matrix.toMatrix j.succ i =
      (M (cols.get i) (rows.get j) : ℚ) := by
  change ((List.replicate cols.length (1 : ℚ) ::
    rows.map fun j => cols.map fun i => (M i j : ℚ)).getD (j.val + 1) []).getD i.val 0 = _
  rw [List.getD_cons_succ,List.getD_eq_getElem _ [] (by simp),List.getElem_map,
      List.getD_eq_getElem _ _ (by simp),List.getElem_map]
  rfl

private theorem rhs (j : Fin rows.length) :
    (table cols rows M).rhs.getD j.succ.val 0 = 0 := by
  simp only [table,Fin.val_succ,List.getD_cons_succ]
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_replicate]

variable [Fintype I]

private theorem equations (hn : cols.Nodup) (hc : ∀ i, i ∈ cols)
    (hr : rows.Nodup) (hd : ∀ j, j ∈ rows) (v : I → ℝ) :
    (∀ j : Fin (rows.length + 1), ∑ i : Fin cols.length,
      ((table cols rows M).matrix.toMatrix j i : ℝ) * v (cols.get i) =
      ((table cols rows M).rhs.getD j.val 0 : ℝ)) ↔
    (∑ i, v i) = 1 ∧ ∀ j, ∑ i, (M i j : ℝ) * v i = 0 := by
  rw [Fin.forall_fin_succ]
  apply and_congr
  · have h : (table cols rows M).rhs.getD 0 0 = 1 := rfl
    rw [← (Decision.enumeration cols hn hc).sum_comp]
    simp only [unit_entry,Fin.val_zero,h,Rat.cast_one,one_mul]
    rfl
  · rw [← (Decision.enumeration rows hr hd).forall_congr_right]
    apply forall_congr'
    intro j
    rw [rhs,Rat.cast_zero,← (Decision.enumeration cols hn hc).sum_comp]
    simp only [entry,Rat.cast_intCast]
    rfl

theorem linear_spec (hn : cols.Nodup) (hc : ∀ i, i ∈ cols)
    (hr : rows.Nodup) (hd : ∀ j, j ∈ rows)
    (x : I → ℝ) (hx : Normal M x)
    (hu : ∀ y : I → ℝ, (∑ i, y i) = 1 → (∀ j, ∑ i, (M i j : ℝ) * y i = 0) → y = x) :
    ∃ q : I → ℚ, linear (encode cols rows M) = cols.map q ∧ Schedule.System.cast q = x := by
  rw [linear,system_eq]
  let e := Decision.enumeration cols hn hc
  let w := Linear.output (table cols rows M)
  obtain ⟨hlen,hw⟩ := Linear.output_spec (table cols rows M) (fun i => x (cols.get i))
    ((equations cols rows M hn hc hr hd x).mpr hx.2)
  change w.length = cols.length at hlen
  let q := fun i => w.getD (e.symm i).val 0
  have hq (i : Fin cols.length) : q (cols.get i) = w.getD i.val 0 := by
    change w.getD (e.symm (e i)).val 0 = _
    rw [e.symm_apply_apply]
  refine ⟨q,?_,?_⟩
  · apply List.ext_getElem (show w.length = (cols.map q).length by rw [List.length_map, hlen])
    intro i hi hj
    rw [List.getElem_map]
    change w[i] = q (cols.get ⟨i,by omega⟩)
    rw [hq,List.getD_eq_getElem _ _ hi]
  · have h := (equations cols rows M hn hc hr hd (Schedule.System.cast q)).mp (by
      intro j
      simp only [Schedule.System.cast,hq]
      exact hw j)
    exact hu _ h.1 h.2

#print axioms linear_spec

-- Fractional, redundant, signed, empty, and inconsistent systems.

#print axioms linear_time
end WTAP.Frontier.Hom
