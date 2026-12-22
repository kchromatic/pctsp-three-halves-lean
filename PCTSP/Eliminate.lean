module

public import PCTSP.Basic

@[expose] public section

/-!
Rational Fourier–Motzkin elimination. If a finite collection of rational
affine inequalities has a feasible point and a lower bound on one coordinate,
the minimum of that coordinate is attained over the rationals. No topology,
boundedness of the remaining coordinates, or LP solver is used.
-/
namespace PCTSP.Eliminate
open Finset

section One
variable {α : Type} {A : Finset α} {a b : α → ℚ}

def Holds (A : Finset α) (a b : α → ℚ) (t : ℚ) : Prop :=
  ∀ r ∈ A, 0 ≤ a r * t + b r

/-- Conditions after eliminating the coordinate t. -/
def Compatible (A : Finset α) (a b : α → ℚ) : Prop :=
  (∀ r ∈ A, a r = 0 → 0 ≤ b r) ∧
  ∀ r ∈ A, 0 < a r → ∀ s ∈ A, a s < 0 → 0 ≤ -a s * b r + a r * b s

private theorem need {t : ℚ} (h : Holds A a b t) : Compatible A a b := by
  constructor
  · intro r hr he
    simpa [he] using h r hr
  · intro r hr hp s hs hn
    linarith only [mul_nonneg (neg_nonneg.mpr hn.le) (h r hr),mul_nonneg hp.le (h s hs)]

/-- When lower half-lines are present, the greatest left endpoint is feasible
and minimizes t. -/
private theorem lower (h : Compatible A a b) (hp : ∃ r ∈ A, 0 < a r) :
    ∃ t, Holds A a b t ∧ (∀ u, Holds A a b u → t ≤ u) ∧
      ∃ r ∈ A, 0 < a r ∧ t = -b r / a r := by
  obtain ⟨i,hi,hip⟩ := hp
  let L := A.filter (fun r => 0 < a r)
  obtain ⟨r, hr, hmax⟩ := L.exists_max_image (fun s => -b s / a s)
    ⟨i,mem_filter.mpr ⟨hi,hip⟩⟩
  obtain ⟨hra,hrp⟩ := mem_filter.mp hr
  refine ⟨-b r / a r,?_,?_,r,hra,hrp,rfl⟩
  · intro s hs
    rcases lt_trichotomy (a s) 0 with hn|hz|hpos
    · have hp := h.2 r hra hrp s hs hn
      have he : a r * (-b r / a r) = -b r := mul_div_cancel₀ _ (ne_of_gt hrp)
      apply nonneg_of_mul_nonneg_right _ hrp
      linarith only [hp,congrArg (fun x => a s * x) he]
    · simpa [hz] using h.1 s hs hz
    · have he := (div_le_iff₀ hpos).mp (hmax s (mem_filter.mpr ⟨hs,hpos⟩))
      linarith only [he]
  · intro u hu
    apply (div_le_iff₀ hrp).mpr
    linarith only [hu r hra]

theorem single : (∃ t, Holds A a b t) ↔ Compatible A a b := by
  constructor
  · rintro ⟨t,h⟩
    exact need h
  · intro h
    by_cases hp : ∃ r ∈ A, 0 < a r
    · obtain ⟨t,ht,_⟩ := lower h hp
      exact ⟨t,ht⟩
    by_cases hn : ∃ r ∈ A, a r < 0
    · have h' : Compatible A (fun r => -a r) b := by
        constructor
        · intro r hr he
          exact h.1 r hr (by simpa using he)
        · intro r hr _ s hs hs'
          exact False.elim (hp ⟨s,hs,neg_neg_iff_pos.mp hs'⟩)
      have neg : ∃ r ∈ A, 0 < -a r := by simpa using hn
      obtain ⟨t,ht,_⟩ := lower h' neg
      refine ⟨-t,fun r hr => ?_⟩
      simpa using ht r hr
    · refine ⟨0,fun r hr => ?_⟩
      have he : a r = 0 := le_antisymm (le_of_not_gt fun hh => hp ⟨r,hr,hh⟩)
        (le_of_not_gt fun hh => hn ⟨r,hr,hh⟩)
      simpa using h.1 r hr he

theorem supported_min (hf : ∃ t, Holds A a b t) (hb : ∃ z, ∀ t, Holds A a b t → z ≤ t) :
    ∃ t, Holds A a b t ∧ (∀ u, Holds A a b u → t ≤ u) ∧
      ∃ r ∈ A, 0 < a r ∧ t = -b r / a r := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨z,hz⟩ := hb
  apply lower (need ht)
  by_contra hn
  have hbad : Holds A a b (z-1) := by
    intro r hr
    have hr' : a r ≤ 0 := le_of_not_gt fun hh => hn ⟨r,hr,hh⟩
    have hd : 0 ≤ t - (z-1) := by linarith only [hz t ht]
    linarith only [ht r hr, mul_nonpos_of_nonpos_of_nonneg hr' hd]
  linarith only [hz _ hbad]

theorem single_min (hf : ∃ t, Holds A a b t) (hb : ∃ z, ∀ t, Holds A a b t → z ≤ t) :
    ∃ t, Holds A a b t ∧ ∀ u, Holds A a b u → t ≤ u := by
  obtain ⟨t,ht,hm,_⟩ := supported_min hf hb
  exact ⟨t,ht,hm⟩

end One

structure Row (I : Type) where
  a : I → ℚ
  b : ℚ
  c : ℚ

variable {I : Type} {A : Finset (Row I)} {S : Finset I} {i : I}

def eval (S : Finset I) (x : I → ℚ) (t : ℚ) (r : Row I) : ℚ :=
  (∑ j ∈ S, r.a j * x j) + (r.b * t + r.c)

def Fits (S : Finset I) (A : Finset (Row I)) (x : I → ℚ) (t : ℚ) : Prop :=
  ∀ r ∈ A, 0 ≤ eval S x t r

def cancel (i : I) (rs : Row I × Row I) : Row I :=
  let r := rs.1
  let s := rs.2
  ⟨fun j => -s.a i * r.a j + r.a i * s.a j, -s.a i * r.b + r.a i * s.b,
    -s.a i * r.c + r.a i * s.c⟩

private theorem eval_cancel (i : I) (x : I → ℚ) (t : ℚ) (r s : Row I) :
    eval S x t (cancel i (r,s)) = -s.a i * eval S x t r + r.a i * eval S x t s := by
  simp only [eval,cancel,add_mul,mul_add,mul_assoc,sum_add_distrib,← mul_sum]
  ring

open scoped Classical in
noncomputable def drop (i : I) (A : Finset (Row I)) : Finset (Row I) :=
  A.filter (fun r => r.a i = 0) ∪
    ((A.filter (fun r => 0 < r.a i)) ×ˢ (A.filter (fun s => s.a i < 0))).image (cancel i)

private theorem projected (i : I) (A : Finset (Row I)) (x : I → ℚ) (t : ℚ) :
    Fits S (drop i A) x t ↔ Compatible A (fun r => r.a i) (eval S x t) := by
  classical
  constructor
  · intro h
    constructor
    · intro r hr hz
      exact h r (mem_union_left _ (mem_filter.mpr ⟨hr,hz⟩))
    · intro r hr hp s hs hn
      rw [← eval_cancel]
      exact h _ (mem_union_right _ (mem_image.mpr ⟨(r,s),
        mem_product.mpr ⟨mem_filter.mpr ⟨hr,hp⟩,mem_filter.mpr ⟨hs,hn⟩⟩,rfl⟩))
  · intro h r hr
    rcases mem_union.mp hr with hr|hr
    · exact h.1 r (mem_filter.mp hr).1 (mem_filter.mp hr).2
    · obtain ⟨⟨u,v⟩,hmem,rfl⟩ := mem_image.mp hr
      obtain ⟨hu,hv⟩ := mem_product.mp hmem
      rw [eval_cancel]
      exact h.2 _ (mem_filter.mp hu).1 (mem_filter.mp hu).2 _
        (mem_filter.mp hv).1 (mem_filter.mp hv).2

theorem eliminate [DecidableEq I] (hi : i ∉ S) (A : Finset (Row I)) (t : ℚ) :
    (∃ x, Fits (insert i S) A x t) ↔ ∃ x, Fits S (drop i A) x t := by
  have val (x : I → ℚ) (r : Row I) :
      eval (insert i S) x t r = r.a i * x i + eval S x t r := by
    simp only [eval,sum_insert hi,add_assoc]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,(projected i A x t).mpr (single.mp ⟨x i,fun r hr => ?_⟩)⟩
    rw [← val]
    exact hx r hr
  · rintro ⟨x,hx⟩
    obtain ⟨u,hu⟩ := single.mpr ((projected i A x t).mp hx)
    refine ⟨Function.update x i u,fun r hr => ?_⟩
    have rest : eval S (Function.update x i u) t r = eval S x t r := by
      unfold eval
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ i by intro he; exact hi (he ▸ hj))]
    rw [val,rest,Function.update_self]
    exact hu r hr

/-- A rational minimizer exists for the distinguished coordinate. -/
theorem rows_min (S : Finset I) (A : Finset (Row I))
    (hf : ∃ t x, Fits S A x t) (hb : ∃ z, ∀ t, (∃ x, Fits S A x t) → z ≤ t) :
    ∃ t, (∃ x, Fits S A x t) ∧ ∀ u, (∃ x, Fits S A x u) → t ≤ u := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty =>
    have he (t : ℚ) : (∃ x, Fits ∅ A x t) ↔ Holds A Row.b Row.c t := by
      simp only [Fits,Holds,eval,sum_empty,zero_add,exists_const]
    simp_rw [he] at hf hb ⊢
    exact single_min hf hb
  | @insert i S hi ih =>
    simp_rw [eliminate hi] at hf hb ⊢
    exact ih _ hf hb


/-- A finite system in variables (x,t). -/
def Poly [Fintype I] (P : (I → ℚ) → ℚ → Prop) : Prop :=
  ∃ A : Finset (Row I), ∀ x t, P x t ↔ Fits univ A x t

namespace Poly
variable [Fintype I] {P Q : (I → ℚ) → ℚ → Prop}

theorem row (r : Row I) (h : ∀ x t, P x t ↔ 0 ≤ eval univ x t r) : Poly P := by
  refine ⟨{r},fun x t => ?_⟩
  simpa [Fits] using h x t

theorem conj (h : Poly P) (k : Poly Q) : Poly (fun x t => P x t ∧ Q x t) := by
  classical
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := k
  refine ⟨A ∪ B,fun x t => ?_⟩
  simp only [ha,hb,Fits,forall_mem_union]

theorem all {α : Type} [Fintype α] {R : (I → ℚ) → ℚ → α → Prop}
    (h : ∀ j, Poly (fun x t => R x t j)) : Poly (fun x t => ∀ j, R x t j) := by
  classical
  choose A ha using h
  refine ⟨univ.biUnion A,fun x t => ?_⟩
  constructor
  · intro hp r hr
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hr
    exact (ha j x t).mp (hp j) _ hj
  · intro hp j
    exact (ha j x t).mpr fun r hr => hp _ (mem_biUnion.mpr ⟨j,mem_univ _,hr⟩)

theorem imp {p : Prop} (h : Poly P) : Poly (fun x t => p → P x t) := by
  by_cases hp : p
  · simpa only [hp,true_implies] using h
  · exact ⟨∅,fun x t => by simp [hp,Fits]⟩

theorem congr (h : Poly P) (he : ∀ x t, P x t ↔ Q x t) : Poly Q := by
  obtain ⟨A,ha⟩ := h
  exact ⟨A,fun x t => (he x t).symm.trans (ha x t)⟩

theorem min (h : Poly P) (hf : ∃ t x, P x t) (hb : ∃ z, ∀ t, (∃ x, P x t) → z ≤ t) :
    ∃ t, (∃ x, P x t) ∧ ∀ u, (∃ x, P x u) → t ≤ u := by
  obtain ⟨A,ha⟩ := h
  simp_rw [ha] at hf hb ⊢
  exact rows_min _ _ hf hb

end Poly
end PCTSP.Eliminate
