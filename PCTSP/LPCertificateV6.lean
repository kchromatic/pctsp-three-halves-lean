module

public import PCTSP.Eliminate

@[expose] public section

/-! A nonnegative-combination certificate at the optimal bound produced by
Fourier–Motzkin elimination. Unlike the existence-only elimination theorem,
this preserves the multipliers of the initial labelled inequalities. -/
namespace PCTSP.Eliminate
open Finset
variable {I L : Type} [Fintype L]

def Combination (orig : L → Row I) (r : Row I) : Prop :=
  ∃ f : L → ℚ, (∀ j, 0 ≤ f j) ∧
    (∀ i, r.a i = ∑ j, f j * (orig j).a i) ∧
    r.b = ∑ j, f j * (orig j).b ∧
    r.c = ∑ j, f j * (orig j).c

theorem Combination.single (orig : L → Row I) (j : L) : Combination orig (orig j) := by
  classical
  refine ⟨fun k => if k = j then 1 else 0,fun k => by dsimp; split <;> norm_num,?_⟩
  simp [ite_mul]

theorem Combination.cancel {orig : L → Row I} {r s : Row I} {i : I}
    (hr : Combination orig r) (hs : Combination orig s)
    (hp : 0 ≤ r.a i) (hn : s.a i ≤ 0) : Combination orig (cancel i (r,s)) := by
  obtain ⟨f,hf,ha,hb,hc⟩ := hr
  obtain ⟨g,hg,ha',hb',hc'⟩ := hs
  refine ⟨fun j => -s.a i * f j + r.a i * g j,
    fun j => add_nonneg (mul_nonneg (neg_nonneg.mpr hn) (hf j)) (mul_nonneg hp (hg j)),?_⟩
  constructor
  · intro j
    simp only [PCTSP.Eliminate.cancel,Prod.fst,Prod.snd,add_mul,sum_add_distrib,mul_assoc,← mul_sum,← ha,← ha']
  constructor
  · simp only [PCTSP.Eliminate.cancel,Prod.fst,Prod.snd,add_mul,sum_add_distrib,mul_assoc,← mul_sum,← hb,← hb']
  · simp only [PCTSP.Eliminate.cancel,Prod.fst,Prod.snd,add_mul,sum_add_distrib,mul_assoc,← mul_sum,← hc,← hc']

/-- The optimal bound comes from a nonnegative combination of the
original rows, with all nondistinguished variable coefficients zero. -/
theorem rows_cert (orig : L → Row I) (S : Finset I) (A : Finset (Row I))
    (hcomb : ∀ r ∈ A, Combination orig r)
    (hzero : ∀ r ∈ A, ∀ i ∉ S, r.a i = 0)
    (hf : ∃ t x, Fits S A x t) (hb : ∃ z, ∀ t, (∃ x, Fits S A x t) → z ≤ t) :
    ∃ t, (∃ x, Fits S A x t) ∧ (∀ u, (∃ x, Fits S A x u) → t ≤ u) ∧
      ∃ r, Combination orig r ∧ (∀ i, r.a i = 0) ∧ 0 < r.b ∧ t = -r.c / r.b := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty =>
    have he (t : ℚ) : (∃ x, Fits ∅ A x t) ↔ Holds A Row.b Row.c t := by
      simp only [Fits,Holds,eval,sum_empty,zero_add,exists_const]
    simp_rw [he] at hf hb ⊢
    obtain ⟨t,ht,hm,r,hr,hpos,hrow⟩ := supported_min hf hb
    exact ⟨t,ht,hm,r,hcomb r hr,fun i => hzero r hr i (notMem_empty i),hpos,hrow⟩
  | @insert i S hi ih =>
    have hcomb' : ∀ r ∈ drop i A, Combination orig r := by
      intro r hr
      rcases mem_union.mp hr with hr|hr
      · exact hcomb r (mem_filter.mp hr).1
      · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hr
        obtain ⟨ha,hb'⟩ := mem_product.mp hab
        obtain ⟨ham,hap⟩ := mem_filter.mp ha
        obtain ⟨hbm,hbn⟩ := mem_filter.mp hb'
        exact (hcomb a ham).cancel (hcomb b hbm) hap.le hbn.le
    have hzero' : ∀ r ∈ drop i A, ∀ j ∉ S, r.a j = 0 := by
      intro r hr j hj
      rcases mem_union.mp hr with hr|hr
      · obtain ⟨hm,hz⟩ := mem_filter.mp hr
        by_cases he : j = i
        · simpa [he] using hz
        · exact hzero r hm j (fun h => (mem_insert.mp h).elim he hj)
      · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hr
        obtain ⟨ha,hb'⟩ := mem_product.mp hab
        obtain ⟨ham,_⟩ := mem_filter.mp ha
        obtain ⟨hbm,_⟩ := mem_filter.mp hb'
        by_cases he : j = i
        · subst j
          simp [cancel]
          ring
        · have ha' := hzero a ham j (fun h => (mem_insert.mp h).elim he hj)
          have hb'' := hzero b hbm j (fun h => (mem_insert.mp h).elim he hj)
          simp [cancel,ha',hb'']
    simp_rw [eliminate hi] at hf hb ⊢
    exact ih _ hcomb' hzero' hf hb

/-- Certificate for a finite labelled LP on all variables. -/
theorem labelled_cert [Fintype I] (orig : L → Row I)
    (hf : ∃ t x, ∀ j, 0 ≤ eval univ x t (orig j))
    (hb : ∃ z, ∀ t, (∃ x, ∀ j, 0 ≤ eval univ x t (orig j)) → z ≤ t) :
    ∃ t, (∃ x, ∀ j, 0 ≤ eval univ x t (orig j)) ∧
      (∀ u, (∃ x, ∀ j, 0 ≤ eval univ x u (orig j)) → t ≤ u) ∧
      ∃ r, Combination orig r ∧ (∀ i, r.a i = 0) ∧ 0 < r.b ∧ t = -r.c / r.b := by
  classical
  let A := univ.image orig
  have he (t : ℚ) : (∃ x, Fits univ A x t) ↔ ∃ x, ∀ j, 0 ≤ eval univ x t (orig j) := by
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,fun j => hx _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)⟩
    · rintro ⟨x,hx⟩
      refine ⟨x,fun r hr => ?_⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      exact hx j
  have hc : ∀ r ∈ A, Combination orig r := by
    intro r hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    exact Combination.single orig j
  have hz : ∀ r ∈ A, ∀ i ∉ (univ : Finset I), r.a i = 0 := by simp
  simp_rw [← he] at hf hb ⊢
  exact rows_cert orig univ A hc hz hf hb

end PCTSP.Eliminate
