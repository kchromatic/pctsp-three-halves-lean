module

public import PCTSP.RuntimeSubtourRoundV11

@[expose] public section

/-! The exact native subtour optimum is also optimal against genuinely
real (not just rational) subtour vectors. -/
namespace PCTSP.RuntimeSubtour
open Finset Model CompactLPSolverV8
set_option maxHeartbeats 1500000

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def realCap (q : V × V → ℝ) (S : Finset V) : ℝ :=
  ∑ e, q e * (Split.sep S e.1 e.2 : ℝ)

noncomputable def realLength (d : V → V → ℚ) (q : V × V → ℝ) : ℝ :=
  ∑ e, q e * (d e.1 e.2 : ℝ)

structure RealSubtour (q : V × V → ℝ) : Prop where
  nn : ∀ e, 0 ≤ q e
  cuts : ∀ S : Finset V, Split.separates univ S → 2 ≤ realCap q S
  loops : ∀ a, q (a,a) = 0
  degree : ∀ a, realCap q {a} = 2

theorem realCap_cast (q : V × V → ℚ) (S : Finset V) :
    realCap (fun e => (q e : ℝ)) S = (Split.cap q S : ℝ) := by
  simp [realCap,Split.cap]

theorem realLength_cast (d : V → V → ℚ) (q : V × V → ℚ) :
    realLength d (fun e => (q e : ℝ)) = (Split.length d q : ℝ) := by
  simp [realLength,Split.length]

theorem cast_subtour (q : V × V → ℚ) (hq : Split.Subtour univ q) :
    RealSubtour (fun e => (q e : ℝ)) := by
  refine ⟨fun e => by exact_mod_cast hq.nn e,?_,?_,?_⟩
  · intro S hs
    rw [realCap_cast]
    exact_mod_cast hq.cuts S hs
  · intro a
    have hz : q (a,a) = 0 := by
      by_contra h
      have hh := hq.supp a a (lt_of_le_of_ne (hq.nn _) (Ne.symm h))
      exact hh.2.2 rfl
    simp [hz]
  · intro a
    simp [realCap_cast,hq.degree a (mem_univ _)]

theorem realCap_eq (q : V × V → ℝ) (S : Finset V) :
    realCap q S = ∑ e ∈ (pairs V).cut S, q e := by
  unfold realCap Graph.cut
  rw [sum_filter]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [Split.sep,pairs,ha,hb]

theorem realCut_to_root (q : V × V → ℝ) (hq : RealSubtour q) (r : V) :
    RealFeasible (pairs V) r q (fun _ => 1) := by
  refine ⟨hq.nn,fun _ => by norm_num,fun _ => le_rfl,rfl,?_⟩
  intro S hr u hu
  rw [← realCap_eq]
  simpa using hq.cuts S ⟨⟨u,mem_univ _,hu⟩,⟨r,mem_univ _,hr⟩⟩

theorem realShift_length (d : V → V → ℚ) (q : V × V → ℝ) :
    realLength (shifted d) q = realLength d q + (∑ v : V, realCap q {v})/2 := by
  have H (a b : V) : (∑ v : V, (Split.sep {v} a b : ℝ)) = if a = b then 0 else 2 := by
    by_cases h : a = b
    · subst b
      have hq := singleton_sep_sum a a
      simp only [if_pos rfl] at hq ⊢
      exact_mod_cast hq
    · have hq := singleton_sep_sum a b
      rw [if_neg h] at hq
      rw [if_neg h]
      exact_mod_cast hq
  simp only [realLength,shifted,Rat.cast_add,mul_add,sum_add_distrib]
  congr 1
  unfold realCap
  rw [sum_comm]
  simp_rw [← mul_sum,H]
  rw [sum_div]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases h : a = b <;> simp [h]

theorem optimal_real {d : V → V → ℚ} (hm : Split.Metric d)
    (hn : 1 < Fintype.card V) (r : V) {x : V × V → ℚ} {y : V → ℚ}
    (hf : Feasible (pairs V) r x y)
    (ho : ∀ a b, RealFeasible (pairs V) r a b →
      (lp (pairCost (shifted d)) (prize d r) y x : ℝ) ≤ realLP (pairCost (shifted d)) (prize d r) b a)
    (z : V × V → ℝ) (hz : RealSubtour z) :
    (Split.length d (Split.eraseLoops x) : ℝ) ≤ realLength d z := by
  have hRat (a : V × V → ℚ) (b : V → ℚ) (hab : Feasible (pairs V) r a b) :
      lp (pairCost (shifted d)) (prize d r) y x ≤ lp (pairCost (shifted d)) (prize d r) b a := by
    have h := ho _ _ (RuntimeMixed.cast_feasible hab)
    rw [RuntimeMixed.realLP_cast] at h
    exact_mod_cast h
  obtain ⟨hy,hq,_⟩ := optimize_subtour hm hn r hf hRat
  have h := ho z (fun _ => 1) (realCut_to_root z hz r)
  have hc : realLP (pairCost (shifted d)) (prize d r) (fun _ => 1) z = realLength (shifted d) z := by
    simp [realLP,realLength,pairCost,mul_comm]
  rw [show y = fun _ => 1 from funext hy,ReverseTransfer.subtour_value,hc] at h
  have hshift := shifted_metric hm
  rw [← Split.erase_cost x hshift,← realLength_cast,
    realShift_length,realShift_length] at h
  simp only [realCap_cast, hq.degree _ (mem_univ _), Rat.cast_ofNat, hz.degree,
    realLength_cast] at h
  linarith

theorem solve_real_spec {n : ℕ} (d : Fin n → Fin n → ℚ) (hm : Split.Metric d) (hn : 1 < n) :
    ∃ q : Fin n × Fin n → ℚ, solve (packMatrix d) = (true,(enumE n).map q) ∧
      Split.Subtour univ q ∧ ∀ z, RealSubtour z → (Split.length d q : ℝ) ≤ realLength d z := by
  let r : Fin n := ⟨0,by omega⟩
  have hr : r.val = 0 := rfl
  obtain ⟨x,y,hans,hf,ho⟩ := GraphTape.solveGraphPrimal_spec (pairs (Fin n)) r
    (pairCost (shifted d)) (prize d r) Fin.val eID (enum n) (enumE n)
    Fin.val_injective eID_injective enum_nodup enumE_nodup enum_in enumE_in
    (fun e => (shifted_metric hm).nonneg e.1 e.2) (prize_nonneg hm r)
  have hRat (a : Fin n × Fin n → ℚ) (b : Fin n → ℚ) (hab : Feasible (pairs (Fin n)) r a b) :
      lp (pairCost (shifted d)) (prize d r) y x ≤ lp (pairCost (shifted d)) (prize d r) b a := by
    have h := ho _ _ (RuntimeMixed.cast_feasible hab)
    rw [RuntimeMixed.realLP_cast] at h
    exact_mod_cast h
  obtain ⟨_,hq,_⟩ := optimize_subtour hm (by simpa using hn) r hf hRat
  refine ⟨Split.eraseLoops x,?_,hq,fun z hz => optimal_real hm (by simpa using hn) r hf ho z hz⟩
  unfold solve
  rw [graphTape_pack d r hr,hans,pairList_pack]
  simp [zip_erase]

theorem optimum_real {n : ℕ} (d : Fin n → Fin n → ℚ) (hm : Split.Metric d) (hn : 1 < n)
    (q : Fin n × Fin n → ℚ) (hmin : ∀ z, Split.Subtour univ z → Split.length d q ≤ Split.length d z) :
    ∀ z, RealSubtour z → (Split.length d q : ℝ) ≤ realLength d z := by
  obtain ⟨q',_,hq',hh⟩ := solve_real_spec d hm hn
  intro z hz
  exact le_trans (by exact_mod_cast hmin q' hq') (hh z hz)

/-- A rounder stated in terms of standard real subtour optimality is
sufficient, since the native rational optimum is optimal over the
reals. -/
def GivenRealOptimalCorrect (ε : ℚ) (rounder : Rounder) : Prop :=
  ∀ (n : ℕ) (d : Fin n → Fin n → ℚ) (r : Fin n) (q : Fin n × Fin n → ℚ),
    r.val = 0 → 2 < n → Split.Metric d →
    (∀ a b, a ≠ b → 0 < d a b) → Split.Subtour univ q →
    (∀ z, RealSubtour z → (Split.length d q : ℝ) ≤ realLength d z) →
    ∃ bs : List (Fin n), rounder (packMatrix d,(enumE n).map q) = bs.map Fin.val ∧
      RuntimeMetricOutput.lastCity r bs = r ∧ (∀ a, a ∈ r::bs) ∧
      RuntimeMetricOutput.metricTravel d r bs ≤ (3/2-ε)*Split.length d q

theorem given_real_implies_given {ε : ℚ} {rounder : Rounder}
    (h : GivenRealOptimalCorrect ε rounder) : GivenOptimalCorrect ε rounder := by
  intro n d r q hr hn hm hpos hq hmin
  exact h n d r q hr hn hm hpos hq (optimum_real d hm (by omega) q hmin)

#print axioms given_real_implies_given
#print axioms solve_real_spec
#print axioms optimum_real
end PCTSP.RuntimeSubtour
