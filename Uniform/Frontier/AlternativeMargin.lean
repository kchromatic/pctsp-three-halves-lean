module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Quantitative separation without a determinant library

For signed integer equations Mx=0, x nonnegative with unit sum, keep a
designated coordinate strictly positive during support reduction. At
the end that coordinate is determined by the equations on the surviving
support. Compare componentwise fractional parts of integer multiples
of x. Their images under M (and their sums) are bounded integers, so
two images coincide. The difference of the two multipliers clears
the designated coordinate. This proof works also for singular M.
-/

namespace WTAP.Time.Alternative.Margin
open Finset
open scoped Classical
noncomputable section

variable {Γ Δ : Type} [Fintype Γ]
variable (M : Δ → Γ → ℤ) (a : Γ)

def lin (x : Γ → ℝ) (i : Δ) := ∑ j, (M i j : ℝ) * x j

def support (x : Γ → ℝ) := univ.filter (fun j => 0 < x j)

def Normal (x : Γ → ℝ) :=
  (∀ j, 0 ≤ x j) ∧ (∑ j, x j) = 1 ∧ (∀ i, lin M x i = 0) ∧ 0 < x a

def Locked (x : Γ → ℝ) :=
  ∀ g : Γ → ℝ, (∀ j, j ∉ support x → g j = 0) →
    ∑ j, g j = 0 → (∀ i, lin M g i = 0) → g a = 0

theorem lin_sub (x y : Γ → ℝ) (t : ℝ) (i : Δ) :
    lin M (fun j => x j - t * y j) i = lin M x i - t * lin M y i := by
  simp only [lin,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem lin_scale (x : Γ → ℝ) (c : ℝ) (i : Δ) :
    lin M (fun j => c * x j) i = c * lin M x i := by
  simp only [lin,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {M a} {x : Γ → ℝ}

/-- The sign is chosen so subtracting g increases the designated mass. -/
theorem direction (h : ¬ Locked M a x) :
    ∃ g : Γ → ℝ, (∀ j, j ∉ support x → g j = 0) ∧
      ∑ j, g j = 0 ∧ (∀ i, lin M g i = 0) ∧ g a < 0 := by
  unfold Locked at h
  push Not at h
  obtain ⟨g,hs,hg,hm,ha⟩ := h
  rcases lt_or_gt_of_ne ha with hn|hp
  · exact ⟨g,hs,hg,hm,hn⟩
  · exact ⟨fun j => (-1)*g j,fun j hj => by simp [hs j hj],
      by simp [hg],fun i => by rw [lin_scale,hm,mul_zero],by simp [hp]⟩

theorem shrink (hx : Normal M a x) (h : ¬ Locked M a x) :
    ∃ y : Γ → ℝ, Normal M a y ∧ support y ⊂ support x := by
  obtain ⟨g,hoff,hs,hm,ha⟩ := direction h
  have hp : (support g).Nonempty := by
    by_contra hneg
    have hu (j : Γ) : g j ≤ 0 := le_of_not_gt fun hpos =>
      hneg ⟨j,mem_filter.mpr ⟨mem_univ _,hpos⟩⟩
    have hlt : ∑ j, g j < 0 :=
      sum_neg' (fun j _ => hu j) ⟨a,mem_univ _,ha⟩
    exact hlt.ne hs
  obtain ⟨r,hr,hmin⟩ := (support g).exists_min_image (fun j => x j / g j) hp
  have hgr : 0 < g r := (mem_filter.mp hr).2
  have hxr : r ∈ support x := by
    by_contra hn
    exact hgr.ne' (hoff r hn)
  let t := x r / g r
  have ht : 0 ≤ t := div_nonneg (hx.1 r) hgr.le
  let y (j : Γ) := x j - t * g j
  have hsub : support y ⊆ support x := by
    intro j hj
    by_contra he
    apply he
    exact mem_filter.mpr ⟨mem_univ _,by simpa [y,hoff j he] using (mem_filter.mp hj).2⟩
  have hzero : y r = 0 := by unfold y t; rw [div_mul_cancel₀ _ hgr.ne',sub_self]
  refine ⟨y,⟨fun j => ?_,?_,fun i => ?_,?_⟩,
    (ssubset_iff_of_subset hsub).mpr ⟨r,hxr,fun hr => (mem_filter.mp hr).2.ne' hzero⟩⟩
  · apply sub_nonneg.mpr
    rcases le_or_gt (g j) 0 with hn|hp'
    · exact (mul_nonpos_of_nonneg_of_nonpos ht hn).trans (hx.1 j)
    · exact (le_div_iff₀ hp').mp (hmin j (mem_filter.mpr ⟨mem_univ _,hp'⟩))
  · simp only [y,sum_sub_distrib,← mul_sum,hs,hx.2.1,mul_zero,sub_zero]
  · unfold y
    rw [lin_sub,hm,hx.2.2.1,mul_zero,sub_zero]
  · exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ht ha.le) hx.2.2.2)

theorem lock (hx : Normal M a x) : ∃ y : Γ → ℝ, Normal M a y ∧ Locked M a y := by
  generalize he : (support x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases h : Locked M a x
    · exact ⟨x,hx,h⟩
    obtain ⟨y,hy,hs⟩ := shrink hx h
    exact ih _ ((card_lt_card hs).trans_eq he) hy rfl

/-- Add the normalization as an extra row. -/
def aug (M : Δ → Γ → ℤ) : Option Δ → Γ → ℤ
  | none, _ => 1
  | some i, j => M i j

theorem normal_int (hx : Normal M a x) (i : Option Δ) :
    ∃ z : ℤ, lin (aug M) x i = z := by
  cases i with
  | none => exact ⟨1,by simp [lin,aug,hx.2.1]⟩
  | some i => exact ⟨0,by rw [Int.cast_zero]; exact hx.2.2.1 i⟩

def rem (x : Γ → ℝ) (m : ℕ) (j : Γ) := Int.fract ((m : ℝ) * x j)

theorem rem_int (hx : Normal M a x) (m : ℕ) (i : Option Δ) :
    ∃ z : ℤ, lin (aug M) (rem x m) i = z := by
  obtain ⟨z,hz⟩ := normal_int hx i
  let g (j : Γ) := ⌊(m:ℝ) * x j⌋
  have he : rem x m = fun j => (m:ℝ) * x j - 1 * (g j : ℝ) := by
    ext j
    rw [one_mul]
    rfl
  refine ⟨(m:ℤ)*z - ∑ j, aug M i j * g j,?_⟩
  rw [he,lin_sub,lin_scale,hz,one_mul]
  simp [lin]

def width (Γ : Type) [Fintype Γ] (B : ℕ) := B + Fintype.card Γ + 2

def exponent (Γ Δ : Type) [Fintype Γ] [Fintype Δ] (B : ℕ) :=
  (Fintype.card Δ + 1) * width Γ B

theorem rem_le {B : ℕ} (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (x : Γ → ℝ) (m : ℕ) (i : Option Δ) :
    |lin (aug M) (rem x m) i| ≤ ((Fintype.card Γ * 2^B : ℕ) : ℝ) := by
  have h (j : Γ) : (aug M i j).natAbs ≤ 2^B := by
    cases i
    · exact Nat.one_le_pow _ _ (by decide)
    · exact hm _ _
  have bound (j : Γ) : |(aug M i j : ℝ) * rem x m j| ≤ ((2^B : ℕ) : ℝ) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ rem x m j from Int.fract_nonneg _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le).trans ?_
    have h₀ : |aug M i j| ≤ ((2^B:ℕ):ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h j
    exact_mod_cast h₀
  unfold lin
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=(univ : Finset Γ)) (fun j _ => bound j)


/-- Encode a signed residue image by translating its interval to the right. -/
theorem code {B : ℕ} (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (hx : Normal M a x) (m : ℕ) (i : Option Δ) :
    ∃ c : Fin (2^width Γ B),
    lin (aug M) (rem x m) i + ((Fintype.card Γ * 2^B : ℕ) : ℝ) = (c.val : ℝ) := by
  let k := Fintype.card Γ * 2^B
  have hc : k < 2^(B + Fintype.card Γ) := by
    unfold k
    rw [add_comm,pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
  have hc' : k+k < 2^width Γ B := by rw [width,pow_add]; omega
  obtain ⟨z,hz⟩ := rem_int hx m i
  have hb : |(z:ℝ)| ≤ (k:ℝ) := by rw [← hz]; exact rem_le hm x m i
  have h : |z| ≤ (k:ℤ) := by exact_mod_cast hb
  obtain ⟨hl,hu⟩ := abs_le.mp h
  refine ⟨⟨(z + k).toNat,by omega⟩,?_⟩
  change _ + (k:ℝ) = (((z + k).toNat : ℕ):ℝ)
  conv_rhs => rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_add,Int.cast_natCast]
  rw [hz]

variable [Fintype Δ]

theorem collide {B : ℕ} (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (hx : Normal M a x) :
    ∃ n m : ℕ, n < m ∧ m ≤ 2^exponent Γ Δ B ∧
      ∀ i, lin (aug M) (rem x m) i = lin (aug M) (rem x n) i := by
  choose C hC using code hm hx
  let N := 2^exponent Γ Δ B
  have hc : Fintype.card (Option Δ → Fin (2^width Γ B)) < Fintype.card (Fin (N+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_option,← pow_mul,
      mul_comm (width Γ B)]
    exact Nat.lt_succ_self _
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun p : Fin (N+1) => C p.val) hc
  have pair : ∃ n m : ℕ, n < m ∧ m ≤ N ∧ C n = C m := by
    rcases lt_or_gt_of_ne huv with h|h
    · exact ⟨u.val,v.val,h,Nat.le_of_lt_succ v.isLt,he⟩
    · exact ⟨v.val,u.val,h,Nat.le_of_lt_succ u.isLt,he.symm⟩
  obtain ⟨n,m,hlt,hb,he⟩ := pair
  refine ⟨n,m,hlt,hb,fun i => ?_⟩
  apply add_right_cancel (b:=((Fintype.card Γ * 2^B : ℕ) : ℝ))
  rw [hC,hC,he]

/-- At a locked point the same residue code forces the designated
coordinate to have a small denominator. -/
theorem margin_locked {B : ℕ} (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (hx : Normal M a x) (hu : Locked M a x) :
    1 ≤ (2:ℝ)^exponent Γ Δ B * x a := by
  obtain ⟨n,m,hlt,hb,he⟩ := collide hm hx
  let g (j : Γ) := rem x m j - 1 * rem x n j
  have hg (i : Option Δ) : lin (aug M) g i = 0 := by
    unfold g
    rw [lin_sub,he,one_mul,sub_self]
  have hs : ∑ j, g j = 0 := by simpa [lin,aug] using hg none
  have off (j : Γ) (hj : j ∉ support x) : g j = 0 := by
    have hz : x j = 0 := le_antisymm
      (le_of_not_gt (fun hp => hj (mem_filter.mpr ⟨mem_univ _,hp⟩))) (hx.1 j)
    simp [g,rem,hz]
  have ha := hu g off hs (fun i => hg (some i))
  unfold g rem Int.fract at ha
  let z := ⌊(m:ℝ) * x a⌋ - ⌊(n:ℝ) * x a⌋
  have hh : ((m-n:ℕ) : ℝ) * x a = (z:ℝ) := by
    unfold z
    rw [Nat.cast_sub hlt.le,Int.cast_sub]
    linarith only [ha]
  have hp : (0:ℤ) < z := by
    apply Int.cast_pos (R:=ℝ) |>.mp
    rw [← hh]
    exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)) hx.2.2.2
  have h1 : (1:ℝ) ≤ z := by exact_mod_cast (show (1:ℤ) ≤ z from hp)
  have hd : ((m-n:ℕ) : ℝ) ≤ (2:ℝ)^exponent Γ Δ B := by
    exact_mod_cast ((Nat.sub_le m n).trans hb)
  exact (h1.trans_eq hh.symm).trans (mul_le_mul_of_nonneg_right hd hx.2.2.2.le)

theorem margin {B : ℕ} (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (hx : Normal M a x) :
    ∃ y : Γ → ℝ, Normal M a y ∧ 1 ≤ (2:ℝ)^exponent Γ Δ B * y a := by
  obtain ⟨y,hy,hr⟩ := lock hx
  exact ⟨y,hy,margin_locked hm hy hr⟩

#print axioms margin

end
end WTAP.Time.Alternative.Margin

