module

public import PCTSP.RealPricesV6
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! The four-terminal, one-region example in Appendix A.2. -/
namespace PCTSP.FreeInteriorExampleV6
open Finset Model Interpolation DiscountedV6
abbrev V := Fin 6
abbrev E := Fin 7
def ends (e : E) : V × V :=
  match e.val with
  | 0 => (0,4)
  | 1 => (1,4)
  | 2 => (2,5)
  | 3 => (3,5)
  | 4 => (4,5)
  | 5 => (0,2)
  | _ => (1,3)
def g : Graph V E := ⟨fun e => (ends e).1,fun e => (ends e).2⟩
def T : Finset V := {0,1,2,3}
def C : Finset V := {4,5}
def U : Finset (Finset V) := {C}
def w : Finset V → ℚ := fun _ => 1
def l (τ : ℚ) (e : E) : ℚ :=
  (if e = 4 then τ else 0) + (if e = 5 then 1 else 0) + (if e = 6 then 1 else 0)
def J0 : Finset E := {0,1,2,3}
def J1 : Finset E := {1,3,4,5}
def J1' : Finset E := {0,2,4,6}
def J2 : Finset E := {5,6}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem classify : ∀ J : Finset E,
    (∀ v : V, (J ∩ g.cut {v}).card % 2 = (T ∩ {v}).card % 2) →
    J = J0 ∨ J = J1 ∨ J = J1' ∨ J = J2 := by decide

theorem all_joins : Join g T J0 ∧ Join g T J1 ∧ Join g T J1' ∧ Join g T J2 := by
  refine ⟨Contraction.of_singletons ?_,Contraction.of_singletons ?_,Contraction.of_singletons ?_,Contraction.of_singletons ?_⟩ <;> decide

private theorem len (τ : ℚ) (J : Finset E) :
    cost (l τ) (ind J) = τ * ind J 4 + ind J 5 + ind J 6 := by
  simp [cost,l,add_mul,sum_add_distrib,ite_mul,Finset.sum_ite_eq']
private theorem cut0 : (J0 ∩ g.cut C).card = 4 := by decide
private theorem cut1 : (J1 ∩ g.cut C).card = 2 := by decide
private theorem cut1' : (J1' ∩ g.cut C).card = 2 := by decide
private theorem cut2 : (J2 ∩ g.cut C).card = 0 := by decide

theorem scores (τ : ℚ) :
    score g (l τ) U w J0 = 2 ∧ score g (l τ) U w J1 = 1+τ ∧
    score g (l τ) U w J1' = 1+τ ∧ score g (l τ) U w J2 = 2 := by
  unfold score
  simp only [U,w,sum_singleton,one_mul,len,mass_ind,cut0,cut1,cut1',cut2]
  rw [show ind J0 4 = 0 by decide,
    show ind J0 5 = 0 by decide,
    show ind J0 6 = 0 by decide,
    show ind J1 4 = 1 by decide,
    show ind J1 5 = 1 by decide,
    show ind J1 6 = 0 by decide,
    show ind J1' 4 = 1 by decide,
    show ind J1' 5 = 0 by decide,
    show ind J1' 6 = 1 by decide,
    show ind J2 4 = 0 by decide,
    show ind J2 5 = 1 by decide,
    show ind J2 6 = 1 by decide]
  norm_num [add_comm]

theorem integral_best {τ : ℚ} (hτ : τ ≤ 1) :
    Best g T (l τ) U w J1 := by
  refine ⟨all_joins.2.1,fun J hJ => ?_⟩
  obtain ⟨h0,h1,h1',h2⟩ := scores τ
  rw [h1]
  rcases classify J (fun v => hJ {v}) with rfl|rfl|rfl|rfl
  · rw [h0]; linarith
  · rw [h1]
  · rw [h1']
  · rw [h2]; linarith


theorem nonneg {τ : ℚ} (hτ : 0 ≤ τ) : ∀ e, 0 ≤ l τ e := by
  intro e; unfold l
  split <;> split <;> split <;> linarith

private theorem affine_formula (τ : ℚ) (q : Finset V → ℝ) (J : Finset E) :
    realAffine g (l τ) U q (DiscountedV6.mult J) = (cost (l τ) (ind J) : ℝ) +
      q C * (((J ∩ g.cut C).card : ℝ) / 2 - 1) := by
  rw [realAffine,U,sum_singleton,DiscountedV6.mult_sum,cost,Rat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [Rat.cast_mul,← mult_cast,Rat.cast_natCast]

theorem affine_values (τ : ℚ) (q : Finset V → ℝ) :
    realAffine g (l τ) U q (DiscountedV6.mult J0) = q C ∧
    realAffine g (l τ) U q (DiscountedV6.mult J1) = 1+τ ∧
    realAffine g (l τ) U q (DiscountedV6.mult J1') = 1+τ ∧
    realAffine g (l τ) U q (DiscountedV6.mult J2) = 2-q C := by
  simp only [affine_formula,cut0,cut1,cut1',cut2,len]
  rw [show ind J0 4 = 0 by decide,
    show ind J0 5 = 0 by decide,
    show ind J0 6 = 0 by decide,
    show ind J1 4 = 1 by decide,
    show ind J1 5 = 1 by decide,
    show ind J1 6 = 0 by decide,
    show ind J1' 4 = 1 by decide,
    show ind J1' 5 = 0 by decide,
    show ind J1' 6 = 1 by decide,
    show ind J2 4 = 0 by decide,
    show ind J2 5 = 1 by decide,
    show ind J2 6 = 1 by decide]
  push_cast
  norm_num
  all_goals (try constructor) <;> ring

theorem price_value {τ : ℚ} (hτ : 0 ≤ τ) :
    RealPriceValue g T (l τ) U w 1 := by
  constructor
  · let q : Finset V → ℝ := fun _ => 1
    have hq : RealPriceBox U w q := by intro S hS; norm_num [q,w]
    refine ⟨q,hq,fun n hn => ?_⟩
    let J := paritySupport n
    have hj : Join g T J := paritySupport_join hn
    have he : ∀ e, DiscountedV6.mult J e ≤ n e := by
      intro e
      by_cases h : e ∈ J
      · rw [DiscountedV6.mult,ite_eq_left h]
        have hh := (mem_filter.mp h).2
        omega
      · simp [DiscountedV6.mult,h]
    have hb : (1:ℝ) ≤ realAffine g (l τ) U q (DiscountedV6.mult J) := by
      obtain ⟨h0,h1,h1',h2⟩ := affine_values τ q
      have hτ' : 0 ≤ (τ : ℝ) := by exact_mod_cast hτ
      rcases classify J (fun v => hj {v}) with hh|hh|hh|hh <;> rw [hh]
      · rw [h0]
      · rw [h1]; linarith
      · rw [h1']; linarith
      · rw [h2]; norm_num [q]
    exact hb.trans (affine_mono (nonneg hτ) (fun S hS => (hq S hS).1) he)
  · intro η q _ h
    obtain ⟨h0,_,_,h2⟩ := affine_values τ q
    have a := h (DiscountedV6.mult J0) (mult_join all_joins.1)
    have b := h (DiscountedV6.mult J2) (mult_join all_joins.2.2.2)
    rw [h0] at a
    rw [h2] at b
    linarith

/-- The gap is exactly the length of the only internal edge. -/
theorem tight {τ : ℚ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    Best g T (l τ) U w J1 ∧ score g (l τ) U w J1 = 1+τ ∧
    RealPriceValue g T (l τ) U w 1 ∧ cost (l τ) (ind ({4} : Finset E)) = τ := by
  refine ⟨integral_best hτ',(scores τ).2.1,price_value hτ,?_⟩
  rw [cost_ind,sum_singleton]
  simp [l,show (4:E) ≠ 5 by decide,show (4:E) ≠ 6 by decide]


theorem fractional_witness (τ : ℚ) :
    ∃ z, admissible g T z ∧ energy g (l τ) U w z = 1 := by
  refine ⟨mix (ind J0) (ind J2) (1/2),admissible_mix (admissible_ind all_joins.1)
    (admissible_ind all_joins.2.2.2) (by norm_num) (by norm_num),?_⟩
  rw [energy,U,sum_singleton,w,one_mul,cost_mix,mass_mix,mass_ind,mass_ind,cut0,cut2,len,len]
  rw [show ind J0 4 = 0 by decide,
    show ind J0 5 = 0 by decide,
    show ind J0 6 = 0 by decide,
    show ind J2 4 = 0 by decide,
    show ind J2 5 = 1 by decide,
    show ind J2 6 = 1 by decide]
  norm_num

end PCTSP.FreeInteriorExampleV6
