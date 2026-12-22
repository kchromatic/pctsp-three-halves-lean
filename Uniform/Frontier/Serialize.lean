module

public import Uniform.Frontier.Reconstruct

@[expose] public section


/-!
Serialize a rational table with the least common denominator. In
particular a repeated compression can use any known grid bound without
multiplying the bit length by the number of surviving rows at each call.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time

def common (w : List ℚ) := (w.map Rat.den).foldl Nat.lcm 1
def serialize (t : Data) := write (common t.2) t

theorem common_pos (w : List ℚ) : 0 < common w := by
  suffices ∀ d : ℕ, 0 < d → 0 < (w.map Rat.den).foldl Nat.lcm d from this 1 (by decide)
  induction w with
  | nil => exact fun _ h => h
  | cons q _ ih => exact fun _ h => ih _ (Nat.lcm_pos h q.den_pos)

theorem common_dvd (w : List ℚ) (d : ℕ) :
    common w ∣ d ↔ ∀ q ∈ w, q.den ∣ d := by
  have aux (a : ℕ) :
      (w.map Rat.den).foldl Nat.lcm a ∣ d ↔ a ∣ d ∧ ∀ q ∈ w, q.den ∣ d := by
    induction w generalizing a with
    | nil => simp
    | cons q w ih =>
      have hl : Nat.lcm a q.den ∣ d ↔ a ∣ d ∧ q.den ∣ d :=
        ⟨fun h => ⟨dvd_trans (Nat.dvd_lcm_left _ _) h,dvd_trans (Nat.dvd_lcm_right _ _) h⟩,
          fun h => Nat.lcm_dvd h.1 h.2⟩
      simp only [List.map_cons,List.foldl_cons,ih,hl,List.forall_mem_cons,and_assoc]
  simpa [common] using aux 1

theorem common_min {w : List ℚ} {d : ℕ} (hd : 0 < d)
    (grid : ∀ q ∈ w, ∃ z : ℤ, (d : ℚ)*q = z) : common w ∣ d := by
  refine (common_dvd w d).mpr fun q hq => ?_
  obtain ⟨z,hz⟩ := grid q hq
  have eq : Rat.divInt z (d : ℤ) = q := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,← hz,mul_comm]
    exact mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hd).ne'
  have h := Rat.den_dvd z d
  rw [eq] at h
  exact_mod_cast h

theorem numerator_eq {q : ℚ} {d : ℕ} (hq : 0 ≤ q) (h : q.den ∣ d) :
    (d : ℚ) * q = (numerator d q : ℚ) := by
  have integral : ∃ z : ℤ, (d : ℚ) * q = z := by
    obtain ⟨k,rfl⟩ := h
    refine ⟨q.num * k,?_⟩
    rw [Nat.cast_mul,mul_right_comm,mul_comm _ q,Rat.mul_den_eq_num,
      Int.cast_mul,Int.cast_natCast]
  obtain ⟨z,hz⟩ := integral
  have hn : (0 : ℚ) ≤ z := hz ▸ mul_nonneg (Nat.cast_nonneg d) hq
  have hp : 0 ≤ z := by exact_mod_cast hn
  rw [numerator,hz,Rat.num_intCast,← Int.cast_natCast,Int.natAbs_of_nonneg hp]

theorem View.packed {X : Type} [Fintype X] {lab : Fin (Fintype.card X) ≃ X}
    {D : Law X} {t : Data} (v : View lab D t) :
    Packed lab D (common t.2) (serialize t) := by
  let d := common t.2
  let z := fun i : Fin D.support.card => numerator d (t.2.getD i.val 0)
  refine ⟨common_pos _,v.order,z,?_,write_eq _ _ v.card v.key (fun _ => rfl)⟩
  intro i
  let q := t.2.getD i.val 0
  have hq : q ∈ t.2 := by
    rw [show q = _ from List.getD_eq_getElem t.2 0 (i.isLt.trans_eq v.len.symm)]
    exact List.getElem_mem _
  have bound : q ≤ 1 :=
    (List.single_le_sum (fun a ha => (v.positive a ha).le) q hq).trans_eq v.total
  have eq : (d : ℚ)*q = z i :=
    numerator_eq (v.positive q hq).le ((common_dvd t.2 d).mp (dvd_refl d) q hq)
  constructor
  · have le : (z i : ℚ) ≤ d := eq ▸ mul_le_of_le_one_right (Nat.cast_nonneg d) bound
    exact_mod_cast le
  · have h := congrArg (fun r : ℚ => (r : ℝ)) eq
    simpa only [Rat.cast_mul,Rat.cast_natCast,q,v.weight] using h

#print axioms View.packed
end WTAP.Frontier.Codec
