module

public import Uniform.Frontier.View
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


/-!
The compression algorithm retains a sublist of masks and changes their
weights. Recover a Law on the original labels without any search through
the set of augmentations. All enumeration witnesses here are proof data.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {lab : Fin (Fintype.card X) ≃ X}
    {D : Law X} {t : Data}

theorem View.of_order {n : ℕ} (e : Fin n ≃ ↥D.support)
    (keys : t.1 = List.ofFn (fun j => mask lab (e j).val))
    (len : t.2.length = n)
    (wt : ∀ i, (t.2.getD i.val 0 : ℝ) = D.p (e i).val) :
    Nonempty (View lab D t) := by
  have hn : n = D.support.card := by simpa using Fintype.card_congr e
  cases hn
  exact ⟨e,keys,len,wt⟩

private theorem from_atoms {n : ℕ} (a : Fin n → Finset X) (inj : Function.Injective a)
    (keys : t.1 = List.ofFn (fun j => mask lab (a j))) (len : t.2.length = n)
    (mass : t.2.sum = 1) (pos : ∀ q ∈ t.2, 0 < q) :
    ∃ Q : Law X, Nonempty (View lab Q t) ∧ ∀ s ∈ Q.support, ∃ i, a i = s := by
  let w (i : Fin n) : ℝ := t.2.getD i.val 0
  have positive (i : Fin n) : 0 < w i := by
    have hi : i.val < t.2.length := len.symm ▸ i.isLt
    unfold w
    rw [Rat.cast_pos,List.getD_eq_getElem _ _ hi]
    exact pos _ (List.getElem_mem _)
  let p := fun s => ∑ i, if a i = s then w i else 0
  have nonneg (s : Finset X) : 0 ≤ p s := by
    refine sum_nonneg fun i _ => ?_
    split
    · exact (positive i).le
    · exact le_rfl
  have total : ∑ s, p s = 1 := by
    unfold p
    rw [sum_comm]
    have hw : ∑ i, w i = 1 := by rw [show ∑ i, w i = _ from sum_weights t.2 len,mass,Rat.cast_one]
    simpa using hw
  let Q : Law X := ⟨p,nonneg,total⟩
  have val (i : Fin n) : Q.p (a i) = w i := by
    change (∑ j, if a j = a i then w j else 0) = w i
    simp [inj.eq_iff]
  have surj (s) (hs : s ∈ Q.support) : ∃ i, a i = s := by
    by_contra! h
    have hz : Q.p s = 0 := by
      change p s = 0
      simp [p,h]
    exact (mem_support.mp hs).ne' hz
  let labA (i : Fin n) : ↥Q.support :=
    ⟨a i,mem_support.mpr (by rw [val]; exact positive i)⟩
  have bij : Function.Bijective labA := by
    refine ⟨fun i j h => inj (congrArg Subtype.val h),?_⟩
    intro s
    obtain ⟨i,hi⟩ := surj _ s.property
    exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective labA bij
  exact ⟨Q,View.of_order e keys len (fun i => (val i).symm),surj⟩

/-- A sublist of a valid support ordering still consists of distinct
sets. No choice of a new output order needs to be computed. -/
theorem View.reconstruct (v : View lab D t) (u : Data)
    (sub : List.Sublist u.1 t.1) (dim : u.2.length = u.1.length)
    (mass : u.2.sum = 1) (pos : ∀ q ∈ u.2, 0 < q) :
    ∃ Q : Law X, Nonempty (View lab Q u) ∧ Q.support ⊆ D.support := by
  let a := fun i => (v.order i).val
  let atoms := List.ofFn a
  have eq : t.1 = atoms.map (mask lab) := by
    rw [v.keys,List.map_ofFn]
    rfl
  have nodup : atoms.Nodup :=
    List.nodup_ofFn_ofInjective (fun _ _ h => v.order.injective (Subtype.ext h))
  rw [eq] at sub
  obtain ⟨ss,inc,out⟩ := List.sublist_map_iff.mp sub
  have keys : u.1 = List.ofFn (fun j => mask lab (ss.get j)) := by
    rw [out]
    simp
  have len : u.2.length = ss.length := by rw [dim,out,List.length_map]
  obtain ⟨Q,hQ,h⟩ := from_atoms ss.get
    (List.nodup_iff_injective_get.mp (nodup.sublist inc)) keys len mass pos
  refine ⟨Q,hQ,?_⟩
  intro s hs
  obtain ⟨i,rfl⟩ := h _ hs
  have entry := inc.subset (List.get_mem ss i)
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp entry
  rw [← hj]
  exact (v.order j).property

#print axioms View.reconstruct
end
end WTAP.Frontier.Codec
