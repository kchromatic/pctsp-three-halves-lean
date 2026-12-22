module

public import Uniform.Frontier.Codec
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section


/-!
A view pairs each positive atom of an original real-valued Law with
exactly one row of a rational table. The order lives in the proof.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {lab : Fin (Fintype.card X) ≃ X}
    {D : Law X} {t : Data}

structure View (lab : Fin (Fintype.card X) ≃ X) (D : Law X) (t : Data) where
  order : Fin D.support.card ≃ ↥D.support
  keys : t.1 = List.ofFn (fun j => mask lab (order j).val)
  len : t.2.length = D.support.card
  weight : ∀ i, (t.2.getD i.val 0 : ℝ) = D.p (order i).val

theorem mem_support {s : Finset X} : s ∈ D.support ↔ 0 < D.p s := by simp [Law.support]

theorem read_view {d : ℕ} {a : Tape} (p : Packed lab D d a) :
    Nonempty (View lab D (read (Fintype.card X) a)) := by
  obtain ⟨hd,order,z,hz,rfl⟩ := p
  rw [read_eq (fun i => mask lab (order i).val) z (by simp [mask]) (fun i => (hz i).1)]
  refine ⟨order,rfl,List.length_ofFn,?_⟩
  intro i
  have hn : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_natCast]
  rw [div_eq_iff hn,mul_comm]
  exact (hz i).2.symm

theorem sum_support (D : Law X) (order : Fin D.support.card ≃ ↥D.support)
    (f : Finset X → ℝ) (hz : ∀ s, D.p s = 0 → f s = 0) :
    ∑ i, f (order i).val = ∑ s, f s := by
  calc
    _ = ∑ s : D.support, f s.val := Equiv.sum_comp order (fun s => f s.val)
    _ = ∑ s ∈ D.support, f s := (Finset.sum_attach D.support f)
    _ = _ := by
      refine Finset.sum_subset (subset_univ _) ?_
      intro s _ hn
      exact hz s (le_antisymm (le_of_not_gt (fun h => hn (mem_support.mpr h))) (D.nonneg s))

theorem list_from_get (w : List ℚ) (n : ℕ) (h : w.length = n) :
    List.ofFn (fun i : Fin n => w.getD i.val 0) = w := by
  apply List.ext_getElem
  · simp [h]
  · intro j _ hj
    rw [List.getElem_ofFn,List.getD_eq_getElem w _ hj]

theorem sum_weights (w : List ℚ) {n : ℕ} (h : w.length = n) :
    ∑ i : Fin n, (w.getD i.val 0 : ℝ) = (w.sum : ℝ) := by
  have eq := congrArg List.sum (list_from_get w n h)
  rw [List.sum_ofFn] at eq
  rw [← eq,Rat.cast_sum]

theorem View.total (v : View lab D t) : t.2.sum = 1 := by
  apply Rat.cast_injective (α := ℝ)
  rw [← sum_weights _ v.len,Rat.cast_one]
  simpa only [v.weight] using
    (sum_support D v.order D.p (fun _ h => h)).trans D.total

theorem View.positive (v : View lab D t) : ∀ q ∈ t.2, 0 < q := by
  intro q hq
  rw [← list_from_get _ _ v.len,List.mem_ofFn] at hq
  obtain ⟨i,rfl⟩ := hq
  apply (Rat.cast_pos (K := ℝ)).mp
  rw [v.weight]
  exact mem_support.mp (v.order i).property

theorem View.key (v : View lab D t) (i : Fin D.support.card) :
    t.1.getD i.val [] = mask lab (v.order i).val := by
  rw [v.keys,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

theorem View.width (v : View lab D t) : ∀ k ∈ t.1, k.length = Fintype.card X := by
  rw [v.keys]
  intro k hk
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hk
  simp [mask]

theorem View.card (v : View lab D t) : t.1.length = D.support.card := by
  rw [v.keys,List.length_ofFn]

#print axioms read_view
end
end WTAP.Frontier.Codec
