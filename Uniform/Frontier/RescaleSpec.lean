module

public import Uniform.Frontier.RescaleCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
Rescaling correctness and projection count, ported from Time.RescaleCut,
Time.Rescale and Time.RescaleOuter. A bound on the margin under strict
feasibility suffices for completeness.
-/
noncomputable section
namespace WTAP.Time.Rescale
open Finset

theorem cut {J : Type} [Fintype J] (z : J → ℕ) (y : J → ℚ) (i : J)
    (hz : ∑ j, z j = 4 * (Fintype.card J)^3)
    (hy : ∑ j, (y j)^2 ≤ 4 * (Fintype.card J : ℚ)^3)
    (hi : ∀ j, z j ≤ z i)
    (p : J → ℝ) (hp : ∀ j, 0 < p j ∧ p j ≤ 1)
    (hdot : ∑ j, (z j : ℝ) * p j = ∑ j, (y j : ℝ) * p j) :
    p i ≤ 1/2 := by
  let n : ℝ := Fintype.card J
  have hn : 0 < n := by
    have := Fintype.card_pos_iff.mpr (show Nonempty J from ⟨i⟩)
    unfold n; exact_mod_cast this
  have hzi : 4*n^2 ≤ z i := by
    have hs : ∑ j, z j ≤ Fintype.card J * z i := by
      simpa using sum_le_sum (s := (univ : Finset J)) (fun j _ => hi j)
    rw [hz] at hs
    have hu : 4*n^3 ≤ n * z i := by unfold n; exact_mod_cast hs
    apply (mul_le_mul_iff_right₀ hn).mp
    linarith only [hu]
  have hy' : ∑ j, (y j : ℝ)^2 ≤ 4*n^3 := by
    unfold n
    have h := (Rat.cast_le (K := ℝ)).mpr hy
    have hs : ((∑ j, y j ^ 2 : ℚ) : ℝ) = ∑ j, ((y j ^ 2 : ℚ) : ℝ) :=
      map_sum (Rat.castHom ℝ) (fun j => y j ^ 2) univ
    rw [hs] at h
    push_cast at h
    exact h
  have hp' : ∑ j, p j ^ 2 ≤ n := by
    have hl (j : J) : p j ^ 2 ≤ 1 := by
      nlinarith only [(hp j).1,(hp j).2]
    simpa [n] using sum_le_sum (s := (univ : Finset J)) (fun j _ => hl j)
  have hc := (sum_mul_sq_le_sq_mul_sq univ (fun j => (y j : ℝ)) p).trans
    (mul_le_mul hy' hp' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [← hdot] at hc
  have huv : (∑ j, (z j : ℝ) * p j) ≤ 2*n^2 := by
    nlinarith only [hc,sq_nonneg n]
  have hu := (mul_le_mul_of_nonneg_right hzi (hp i).1.le).trans
    (single_le_sum (f := fun j => (z j : ℝ)*p j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hp j).1.le) (mem_univ i))
  apply (mul_le_mul_iff_right₀ (show 0 < 4*n^2 by positivity)).mp
  linarith only [hu,huv]

variable {J K : Type} [Fintype J] [Fintype K] (A : Matrix J K)

section Inner

theorem identity (z w : J → ℕ) :
    ∑ i, (z i : ℚ) * proj A w i = ∑ i, proj A z i * proj A w i := by
  rw [← sub_eq_zero,← sum_sub_distrib]
  obtain ⟨v,hv⟩ := (ps A w).1
  simp only [← sub_mul]
  simp only [hv,mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_eq_zero fun k _ => by rw [← sum_mul, (ps A z).2, zero_mul]

theorem real_identity (z : J → ℕ) (v : K → ℝ) :
    ∑ i, (z i : ℝ) * val A v i = ∑ i, (proj A z i : ℝ) * val A v i := by
  rw [← sub_eq_zero,← sum_sub_distrib]
  simp only [← sub_mul]
  simp only [val,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  have hs := congrArg (Rat.castHom ℝ) ((ps A z).2 k)
  simp only [map_sum,map_mul,map_sub,map_intCast,map_natCast,map_zero] at hs
  change (∑ j, ((z j : ℝ) - (proj A z j : ℝ)) * (A j k : ℝ)) = 0 at hs
  rw [← sum_mul,hs,zero_mul]

theorem success (z : J → ℕ) (h : ∀ i, 0 < proj A z i) : strict A := by
  obtain ⟨v,hv⟩ := (ps A z).1
  refine ⟨fun k => (v k : ℝ),fun i => ?_⟩
  have hh := (Rat.cast_pos (K := ℝ)).mpr (h i)
  rw [hv] at hh
  have hsum := map_sum (Rat.castHom ℝ) (fun k => (A i k : ℚ)*v k) univ
  change ((∑ k, (A i k : ℚ)*v k : ℚ) : ℝ) = ∑ k, ((↑(A i k)*v k : ℚ) : ℝ) at hsum
  rw [hsum] at hh
  push_cast at hh
  exact hh

def energy (z : J → ℕ) := ∑ i, proj A z i ^ 2

theorem init_energy : energy A (fun _ => 0) = 0 := by
  have h := identity A (fun _ => 0) (fun _ => 0)
  simpa [energy, sq] using h.symm

variable [LinearOrder J]

theorem inc_sum (z : J → ℕ) (i : J) :
    (∑ j, inc z i j) = (∑ j, z j) + 1 := by simp [inc,sum_add_distrib]

/-- If the projected count at i is nonpositive, one more copy of the
i-th coordinate increases squared norm by at most one. -/
theorem energy_step (z : J → ℕ) (i : J) (hi : proj A z i ≤ 0) :
    energy A (inc z i) ≤ energy A z + 1 := by
  let w := inc z i
  let t (j : J) : ℚ := if j = i then 1 else 0
  have he : (∑ j, ((proj A z j + t j) * proj A w j)) = energy A w := by
    simp only [add_mul,sum_add_distrib]
    rw [← identity A z w]
    simp only [energy,sq]
    rw [← identity A w w]
    simp [w,t,inc,add_mul,sum_add_distrib]
  have hpos : (∑ j, proj A w j ^ 2) ≤ (∑ j, (proj A z j + t j)^2) := by
    have hh := sum_nonneg (s := univ) (fun j _ => sq_nonneg
      ((proj A z j + t j) - proj A w j))
    simp only [sub_sq, mul_assoc, sum_add_distrib,sum_sub_distrib,← mul_sum] at hh
    unfold energy at he
    linarith only [hh,he]
  refine hpos.trans ?_
  simp only [add_sq, sum_add_distrib]
  simp [energy,t]
  linarith

variable [Nonempty J]

theorem heaviest_max (z : J → ℕ) (j : J) : z j ≤ z (heaviest z) := by
  have hmem : heaviest z ∈ univ.filter (fun i => z i = univ.sup z) := min'_mem _ _
  have ht := (mem_filter.mp hmem).2
  rw [ht]
  exact le_sup (mem_univ _)

theorem scan_spec (r : ℕ) (z : J → ℕ)
    (ht : (∑ j, z j) + r = rounds J)
    (he : energy A z ≤ ((∑ j, z j : ℕ) : ℚ)) :
    outcome A (scan A r z).1 ∧ (scan A r z).2 ≤ r+1 := by
  induction r generalizing z with
  | zero =>
    simp only [scan,outcome,le_refl,and_true]
    intro v hv
    rw [Nat.add_zero] at ht
    rw [ht,rounds] at he
    push_cast at he
    exact cut z (proj A z) _ ht he (heaviest_max z) _ hv (real_identity A z v)
  | succ r ih =>
    rw [scan]; dsimp only
    split
    next h =>
      let i := (univ.filter (fun j => proj A z j ≤ 0)).min' h
      have hi : proj A z i ≤ 0 := (mem_filter.mp (min'_mem (univ.filter (fun j => proj A z j ≤ 0)) h)).2
      have hs := energy_step A z i hi
      obtain ⟨hg,hc⟩ := ih (inc z i) (by rw [inc_sum];omega)
        (by rw [inc_sum,Nat.cast_add,Nat.cast_one];exact hs.trans (add_le_add he le_rfl))
      exact ⟨hg,by change 1 + (scan A r (inc z i)).2 ≤ _; omega⟩
    next h =>
      refine ⟨success A z (fun i => ?_),by simp⟩
      exact lt_of_not_ge (fun hh => h ⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)

end Inner

omit [Fintype J] in
theorem val_scaled (a : J → ℕ) (v : K → ℝ) (i : J) :
    val (scaled A a) v i = 2^(a i) * val A v i := by
  simp [scaled,val,mul_sum,mul_assoc]

omit [Fintype J] in
theorem unscale {a : J → ℕ} (h : strict (scaled A a)) : strict A := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v,fun j => ?_⟩
  have hh := hv j
  rw [val_scaled] at hh
  exact pos_of_mul_pos_right hh (by positivity)

def good (a : J → ℕ) (B : ℕ) :=
  ∀ v, (∀ j, 1 ≤ val A v j ∧ val A v j ≤ 2^B) →
        ∀ j, val (scaled A a) v j ≤ 2^B

omit [Fintype J] in
theorem good_zero (B : ℕ) : good A (fun _ => 0) B := by
  intro v hv j
  simpa [val_scaled] using (hv j).2

variable [LinearOrder J]
omit [Fintype J] in
theorem good_next {a : J → ℕ} {B : ℕ} (hg : good A a B) (i : J)
    (hi : outcome (scaled A a) (some i)) : good A (inc a i) B := by
  intro v hv j
  have hv' (k : J) : 0 < val (scaled A a) v k := by
    rw [val_scaled]
    exact mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (hv k).1)
  have he (k : J) :
      val (scaled A a) (fun l => v l / 2^B) k = val (scaled A a) v k / 2^B := by
    simp only [val,div_eq_mul_inv,sum_mul,mul_assoc]
  have hcut : val (scaled A a) v i / 2^B ≤ 1/2 := by
    rw [← he]
    apply hi (fun l => v l / 2^B)
    intro k
    rw [he]
    exact ⟨div_pos (hv' k) (by positivity), (div_le_one (by positivity)).mpr (hg v hv k)⟩
  have hhalf := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^B)).mp hcut
  rw [val_scaled,inc]
  by_cases h : j = i
  · rw [h, ite_eq_left rfl,pow_succ]
    rw [val_scaled] at hhalf
    linarith only [hhalf]
  · rw [ite_eq_right h,Nat.add_zero,← val_scaled]
    exact hg v hv j

omit [LinearOrder J] in
theorem impossible {a : J → ℕ} {B : ℕ} (hg : good A a B)
    (hh : Fintype.card J * B < ∑ j, a j) : ¬margin A B := by
  rintro ⟨v,hv⟩
  apply hh.not_ge
  have hab (j : J) : a j ≤ B := by
    have h := hg v hv j
    rw [val_scaled] at h
    have hle : (2:ℝ)^(a j) ≤ 2^B :=
      (le_mul_of_one_le_right (by positivity) (hv j).1).trans h
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hle
  simpa using sum_le_sum (s := (univ : Finset J)) (fun j _ => hab j)

variable [Nonempty J]

theorem outer_spec {B : ℕ} (fuel : ℕ) (a : J → ℕ) (hg : good A a B)
    (hn : Fintype.card J * B < (∑ j, a j) + fuel) :
    ((outer A fuel a).1 = true → strict A) ∧
    (margin A B → (outer A fuel a).1 = true) ∧
    (outer A fuel a).2 ≤ fuel * (rounds J + 1) := by
  induction fuel generalizing a with
  | zero =>
    rw [Nat.add_zero] at hn
    simp [outer,impossible A hg hn]
  | succ fuel ih =>
    obtain ⟨hs,hc⟩ := scan_spec (scaled A a) (rounds J) (fun _ => 0)
      (by simp) (by simp [init_energy])
    rw [outer]
    dsimp only
    cases he : (scan (scaled A a) (rounds J) (fun _ => 0)).1 with
    | none =>
      rw [he] at hs
      exact ⟨fun _ => unscale A hs,fun _ => rfl,hc.trans
        (by rw [Nat.succ_mul];omega)⟩
    | some i =>
      rw [he] at hs
      obtain ⟨ha,hb,ht⟩ := ih (inc a i) (good_next A hg i hs) (by rw [inc_sum];omega)
      refine ⟨ha,hb,?_⟩
      rw [Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hc ht

theorem run_spec (B : ℕ) (h : strict A → margin A B) :
    ((run A B).1 = true ↔ strict A) ∧
    (run A B).2 ≤ (Fintype.card J*B + 1) * (4*(Fintype.card J)^3 + 1) := by
  obtain ⟨hs,hm,hc⟩ := outer_spec A (Fintype.card J*B + 1) (fun _ => 0)
    (good_zero A B) (by simp)
  exact ⟨⟨hs,hm ∘ h⟩,hc⟩

#print axioms scan_spec
#print axioms run_spec
end WTAP.Time.Rescale
