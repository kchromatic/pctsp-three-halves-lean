module

public import Uniform.Frontier.Inner

@[expose] public section


/-!
Agreement with the mathematical scan. Both searches choose the least
eligible row. Uniqueness of the projected vector makes the tests independent
of the solution chosen for the normal equations.
-/
namespace WTAP.Frontier.Inner
open Cslib.LinearAlgebra WTAP.Time Finset

section
variable {n : ℕ} (f : ℕ → Bool) (s : Finset (Fin n)) (hf : ∀ i : Fin n, f i.val ↔ i ∈ s)
include hf

theorem first_min (d : ℕ) (hs : s.Nonempty) :
    Selection.first n f d = (s.min' hs).val := by
  let i := s.min' hs
  have he : (List.range n).find? f = some i.val := by
    refine List.find?_eq_some_iff_getElem.mpr ⟨(hf i).mpr (min'_mem _ _),
      i.val,by simp,List.getElem_range _,?_⟩
    intro j hj
    rw [List.getElem_range,Bool.not_eq_true',← Bool.not_eq_true]
    intro h
    exact Nat.not_le.mpr hj (min'_le s ⟨j,hj.trans i.isLt⟩ ((hf _).mp h))
  rw [Selection.first,he]
  rfl

theorem first_default (d : ℕ) (hs : ¬ s.Nonempty) : Selection.first n f d = d := by
  have he : (List.range n).find? f = none := by
    apply List.find?_eq_none.mpr
    intro j hj h
    exact hs ⟨⟨j,List.mem_range.mp hj⟩,(hf _).mp h⟩
  rw [Selection.first,he]
  rfl
end

theorem max_eq {n : ℕ} (z : Fin n → ℕ) :
    (List.ofFn z).foldl max 0 = univ.sup z := by
  change (0 :: List.ofFn z).max (by simp) = _
  apply le_antisymm
  · rw [List.max_le_iff]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Nat.zero_le _
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact Finset.le_sup (mem_univ i)
  · apply Finset.sup_le
    intro i _
    exact List.le_max_of_mem (by simp [List.mem_ofFn])

theorem pick_spec {n : ℕ} [NeZero n] (z : Fin n → ℕ) (d : ℕ) :
    pick d (List.ofFn z) = (Rescale.heaviest z).val := by
  rw [pick,List.length_ofFn,max_eq,Rescale.heaviest]
  apply first_min
  intro i
  simp

variable (A : RatTable) (B : Rescale.Matrix (Fin A.numRows) (Fin A.numCols))

theorem bad_spec (h : ∀ i j, A.toMatrix i j = (B i j : ℚ))
    (z : Fin A.numRows → ℕ) (i : Fin A.numRows) :
    (Projection.project A ((List.ofFn z).map fun v : ℕ => (v : ℚ))).getD i.val 0 ≤ 0 ↔
      i ∈ univ.filter (fun j => Rescale.proj B z j ≤ 0) := by
  let v := (List.ofFn z).map fun a : ℕ => (a : ℚ)
  have he : Projection.vec (Projection.project A v) A.numRows = Rescale.proj B z := by
    apply Projection.eq_of_spec
    · simpa only [h] using (Rescale.ps B z).1
    · simpa only [h,Projection.vec,Projection.get,v,List.map_ofFn,Raw.tab_get,
        Function.comp_apply] using (Rescale.ps B z).2
  rw [mem_filter,and_iff_right (mem_univ i),← he]
  rfl

variable [NeZero A.numRows] (h : ∀ i j, A.toMatrix i j = (B i j : ℚ))
include h

theorem iter_spec (fuel : ℕ) (z : Fin A.numRows → ℕ) :
    pick A.numRows ((step A)^[fuel] (List.ofFn z)) =
      ((Rescale.scan B fuel z).1.map Fin.val).getD A.numRows := by
  induction fuel generalizing z with
  | zero => rw [Rescale.scan,Function.iterate_zero_apply,pick_spec]; rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply,Rescale.scan,step]
    simp only [List.length_ofFn,bad]
    let f := fun j => decide
      ((Projection.project A ((List.ofFn z).map fun v : ℕ => (v : ℚ))).getD j 0 ≤ 0)
    let s := univ.filter (fun j => Rescale.proj B z j ≤ 0)
    have ht : ∀ i : Fin A.numRows, f i.val ↔ i ∈ s := fun i =>
      decide_eq_true_iff.trans (bad_spec A B h z i)
    by_cases hs : s.Nonempty
    · rw [dite_eq_left hs,first_min f s ht _ hs,ite_eq_left (Fin.isLt _),bump_spec]
      exact ih _
    · rw [dite_eq_right hs,first_default f s ht _ hs,ite_eq_right (Nat.lt_irrefl _),
        Function.iterate_fixed (step_nil A)]
      simp [pick,Selection.first]

theorem scan_spec : scan A =
    ((Rescale.scan B (Rescale.rounds (Fin A.numRows)) (fun _ => 0)).1.map Fin.val).getD
      A.numRows := by
  simpa only [scan,Rescale.rounds,Fintype.card_fin,List.ofFn_const] using
    iter_spec A B h (4 * A.numRows ^ 3) (fun _ => 0)

#print axioms scan_spec
end WTAP.Frontier.Inner
