module

public import PCTSP.Eliminate
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-!
The forward direction of Fourier–Motzkin elimination is sound over arbitrary
linearly ordered extension fields. The final lower-bound row, which supports
the rational minimum, thus gives the same lower bound over the larger field.
-/
namespace PCTSP.Eliminate
open Finset
variable {I R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Finset (Row I)} {S : Finset I} {i : I} {y : I → R} {u : R}

def evalExt (S : Finset I) (y : I → R) (u : R) (r : Row I) : R :=
  (∑ j ∈ S, (r.a j : R) * y j) + ((r.b : R) * u + (r.c : R))

def FitsExt (S : Finset I) (A : Finset (Row I)) (y : I → R) (u : R) : Prop :=
  ∀ r ∈ A, 0 ≤ evalExt S y u r

private theorem ext_cancel (i : I) (y : I → R) (u : R) (r s : Row I) :
    evalExt S y u (cancel i (r,s)) =
      -(s.a i : R) * evalExt S y u r + (r.a i : R) * evalExt S y u s := by
  simp only [evalExt,cancel,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,add_mul,mul_add,
    mul_assoc,sum_add_distrib,← mul_sum]
  ring

theorem FitsExt.project [DecidableEq I] (hi : i ∉ S) (h : FitsExt (insert i S) A y u) :
    FitsExt S (drop i A) y u := by
  classical
  have rest (r) (hr : r ∈ A) : 0 ≤ (r.a i : R) * y i + evalExt S y u r := by
    simpa only [evalExt,sum_insert hi,add_assoc] using h r hr
  intro r hr
  rcases mem_union.mp hr with hr|hr
  · obtain ⟨hra,he⟩ := mem_filter.mp hr
    simpa [he] using rest r hra
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hr
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    obtain ⟨hb,hn⟩ := mem_filter.mp hb
    have pa : 0 ≤ (a.a i : R) := by exact_mod_cast (show 0 < a.a i from hp).le
    have nb : (b.a i : R) ≤ 0 := by exact_mod_cast (show b.a i < 0 from hn).le
    rw [ext_cancel]
    linarith only [mul_nonneg (neg_nonneg.mpr nb) (rest a ha),mul_nonneg pa (rest b hb)]

/-- Any rational lower bound on a nonempty rational system holds for all
solutions over an ordered field extension. -/
theorem rows_transfer {z : ℚ} (S : Finset I) (A : Finset (Row I))
    (hf : ∃ t x, Fits S A x t) (hb : ∀ t, (∃ x, Fits S A x t) → z ≤ t)
    (hy : FitsExt S A y u) : (z : R) ≤ u := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty =>
    have he (t : ℚ) : (∃ x, Fits ∅ A x t) ↔ Holds A Row.b Row.c t := by
      simp only [Fits,Holds,eval,sum_empty,zero_add,exists_const]
    simp_rw [he] at hf hb
    obtain ⟨t,ht,_,r,hr,hpos,hrow⟩ := supported_min hf ⟨z,hb⟩
    have hz : (z : R) ≤ (t : R) := by exact_mod_cast hb t ht
    apply hz.trans
    have hpos' : 0 < (r.b : R) := by exact_mod_cast hpos
    have hbound : 0 ≤ (r.b : R) * u + (r.c : R) := by simpa [evalExt] using hy r hr
    rw [hrow,Rat.cast_div,Rat.cast_neg]
    apply (div_le_iff₀ hpos').mpr
    linarith only [hbound]
  | @insert i S hi ih =>
    simp_rw [eliminate hi] at hf hb
    exact ih _ hf hb (hy.project hi)

/-- P is given by rational rows that are satisfied at the fixed point
(y,u) over the larger field. -/
def Safe [Fintype I] (y : I → R) (u : R) (P : (I → ℚ) → ℚ → Prop) : Prop :=
  ∃ A : Finset (Row I), (∀ x t, P x t ↔ Fits univ A x t) ∧ FitsExt univ A y u

namespace Safe
variable [Fintype I] {P Q : (I → ℚ) → ℚ → Prop}

section
omit [IsStrictOrderedRing R]

theorem row (r : Row I) (h : ∀ x t, P x t ↔ 0 ≤ eval univ x t r)
    (hf : 0 ≤ evalExt univ y u r) : Safe y u P := by
  refine ⟨{r},fun x t => ?_,?_⟩
  · simpa [Fits] using h x t
  · simpa [FitsExt] using hf

theorem conj (h : Safe y u P) (k : Safe y u Q) : Safe y u (fun x t => P x t ∧ Q x t) := by
  classical
  obtain ⟨A,ha,ha'⟩ := h
  obtain ⟨B,hb,hb'⟩ := k
  refine ⟨A ∪ B,fun x t => ?_,?_⟩
  · simp only [ha,hb,Fits,forall_mem_union]
  · simpa only [FitsExt,forall_mem_union] using And.intro ha' hb'

theorem all {α : Type} [Fintype α] {F : (I → ℚ) → ℚ → α → Prop}
    (h : ∀ j, Safe y u (fun x t => F x t j)) : Safe y u (fun x t => ∀ j, F x t j) := by
  classical
  choose A ha hb using h
  refine ⟨univ.biUnion A,fun x t => ?_,?_⟩
  · constructor
    · intro hp r hr
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hr
      exact (ha j x t).mp (hp j) _ hj
    · intro hp j
      exact (ha j x t).mpr fun r hr => hp _ (mem_biUnion.mpr ⟨j,mem_univ _,hr⟩)
  · intro r hr
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hr
    exact hb j r hj

theorem imp {p : Prop} (h : p → Safe y u P) : Safe y u (fun x t => p → P x t) := by
  by_cases hp : p
  · simpa only [hp,true_implies] using h hp
  · exact ⟨∅,fun x t => by simp [hp,Fits],by simp [FitsExt]⟩

theorem congr (h : Safe y u P) (he : ∀ x t, P x t ↔ Q x t) : Safe y u Q := by
  obtain ⟨A,ha,hb⟩ := h
  exact ⟨A,fun x t => (he x t).symm.trans (ha x t),hb⟩

end

theorem transfer {z : ℚ} (h : Safe y u P) (hf : ∃ t x, P x t)
    (hb : ∀ t, (∃ x, P x t) → z ≤ t) : (z : R) ≤ u := by
  obtain ⟨A,ha,hx⟩ := h
  simp_rw [ha] at hf hb
  exact rows_transfer _ _ hf hb hx

end Safe
end PCTSP.Eliminate
