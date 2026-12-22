module

public import PCTSP.ProjectedBoxV12

@[expose] public section

/-! The nearby price box remains a discounted-join instance with free
interiors. The manuscript's near-box inequality follows from the
previously checked rational rounding theorem. -/
namespace PCTSP.ProjectedBoxV12
open Finset Model Interpolation
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
variable {Δ opt : ℚ}

def rates (g : Graph V E) (z : E → ℚ) (C : Finset V) : ℚ := mass z (g.cut C)-2

def affine (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (p : Finset V → ℚ) (z : E → ℚ) : ℚ :=
  cost l z + ∑ C ∈ U, p C * rates g z C

noncomputable def nearValue (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (p c : Finset V → ℚ) (Δ : ℚ) (z : E → ℚ) : ℚ :=
  affine g l U (pick U p c Δ (rates g z)) z

noncomputable def varying (U : Finset (Finset V)) (p c : Finset V → ℚ) (Δ : ℚ) : Finset (Finset V) :=
  U.filter fun C => lower U p c Δ C < upper U p c Δ C

noncomputable def newLen (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (p c : Finset V → ℚ) (Δ : ℚ) (e : E) : ℚ :=
  l e + Second.load g U (lower U p c Δ) e

noncomputable def newToll (U : Finset (Finset V)) (p c : Finset V → ℚ) (Δ : ℚ)
    (C : Finset V) : ℚ := upper U p c Δ C - lower U p c Δ C

variable {l : E → ℚ} {p c : Finset V → ℚ}
variable (hr : 0 < U.card) (hΔ : 0 < Δ)
variable (hp : ∀ A ∈ U, 0 ≤ p A ∧ p A ≤ c A)
variable (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
variable (ht : ∀ C ∈ U, Disjoint T C)
variable (hl : ∀ e, 0 ≤ l e)
variable (hf : Contraction.FreeInterior g U l)

include hΔ hp hl in
lemma newLen_nn (e : E) : 0 ≤ newLen g l U p c Δ e := by
  unfold newLen Second.load
  apply add_nonneg (hl e)
  apply sum_nonneg
  intro C hC
  split_ifs
  · exact lower_nn hΔ hp C hC
  · exact le_rfl

include hΔ hp lam hf in
lemma newLen_free : Contraction.FreeInterior g (varying U p c Δ) (newLen g l U p c Δ) := by
  intro A hA S hS hs
  obtain ⟨hAU,hvary⟩ := mem_filter.mp hA
  obtain ⟨e,he,ha,hb,h0⟩ := hf A hAU S hS hs
  refine ⟨e,he,ha,hb,?_⟩
  have hh : Second.load g U (lower U p c Δ) e = 0 := by
    apply sum_eq_zero
    intro C hC
    by_cases hcut : e ∈ g.cut C
    · simp only [hcut,ite_true]
      by_contra hpos
      have hlow : 0 < lower U p c Δ C := lt_of_le_of_ne (lower_nn hΔ hp C hC) (Ne.symm hpos)
      rcases lam A hAU C hC with hAC|hCA|hdisj
      · rcases Contraction.mem_cut.mp hcut with hc|hc
        · exact hc.2 (hAC hb)
        · exact hc.2 (hAC ha)
      · have hstrict : C ⊂ A := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hCA,?_⟩
          intro h
          subst C
          rcases Contraction.mem_cut.mp hcut with hc|hc
          · exact hc.2 hb
          · exact hc.2 ha
        exact (ne_of_lt hvary) (fixed_eq (positive_lower_ancestor hC hstrict hlow))
      · rcases Contraction.mem_cut.mp hcut with hc|hc
        · exact (disjoint_left.mp hdisj) ha hc.1
        · exact (disjoint_left.mp hdisj) hb hc.1
    · simp [hcut]
  simp [newLen,h0,hh]

include hr hΔ hp in
lemma nearValue_energy (z : E → ℚ) :
    nearValue g l U p c Δ z =
      energy g (newLen g l U p c Δ) (varying U p c Δ) (newToll U p c Δ) z -
        2*(∑ C ∈ U, lower U p c Δ C) := by
  have hcost : cost (newLen g l U p c Δ) z =
      cost l z + ∑ C ∈ U, lower U p c Δ C * mass z (g.cut C) := by
    rw [← Second.sum_load]
    simp [newLen,cost,add_mul,sum_add_distrib]
  unfold nearValue affine energy
  rw [hcost]
  have hsum : ∑ C ∈ U, pick U p c Δ (rates g z) C * rates g z C =
      (∑ C ∈ U, lower U p c Δ C * rates g z C) +
      ∑ C ∈ varying U p c Δ, newToll U p c Δ C * max (rates g z C) 0 := by
    unfold varying
    rw [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro C hC
    by_cases h : lower U p c Δ C < upper U p c Δ C
    · rw [if_pos h]
      by_cases hg : 0 ≤ rates g z C
      · simp only [pick,if_pos hg,max_eq_left hg,newToll]
        ring
      · simp [pick,hg,max_eq_right (le_of_not_ge hg)]
    · rw [if_neg h]
      have he := le_antisymm (lower_le_upper hr hΔ hp C hC) (le_of_not_gt h)
      by_cases hg : 0 ≤ rates g z C <;> simp [pick,hg,he]
  rw [hsum]
  unfold rates
  simp only [mul_sub,sum_sub_distrib,mul_comm (lower U p c Δ _) 2,← mul_sum]
  ring

lemma rate_ge_neg (J : Finset E) (A : Finset V) : -2 ≤ rates g (ind J) A := by
  unfold rates
  rw [mass_ind]
  have hh : (0 : ℚ) ≤ (J ∩ g.cut A).card := by positivity
  linarith

lemma rate_gap {J : Finset E} (hj : Join g T J) {A : Finset V} (ha : Disjoint T A) :
    rates g (ind J) A ≤ -2 ∨ rates g (ind J) A = 0 ∨ 2 ≤ rates g (ind J) A := by
  unfold rates
  rw [mass_ind]
  have hpar : Even (J ∩ g.cut A).card := by
    rw [Nat.even_iff,hj,disjoint_iff_inter_eq_empty.mp ha,card_empty]
  obtain ⟨k,hk⟩ := hpar
  rw [hk]
  push_cast
  by_cases h0 : k = 0
  · left; simp [h0]
  · by_cases h1 : k = 1
    · right; left; norm_num [h1]
    · right; right
      have hh : (2 : ℚ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      linarith

lemma missed_descendant {J : Finset E} (hj : Join g T J) (hm : Minimal g T J)
    {A C : Finset V} (ha : Disjoint T A) (hCA : C ⊆ A)
    (hmiss : rates g (ind J) A < 0) : rates g (ind J) C = -2 := by
  have hzero : (J ∩ g.cut A).card = 0 := by
    have hh := rate_gap hj ha
    unfold rates at hh hmiss
    rw [mass_ind] at hh hmiss
    have h' : ((J ∩ g.cut A).card : ℚ) ≤ 0 := by rcases hh with hh|hh|hh <;> linarith
    exact_mod_cast (le_antisymm h' (by positivity))
  have hemp : J ∩ g.cut A = ∅ := card_eq_zero.mp hzero
  have hC : J ∩ g.cut C = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨hJ,hcut⟩ := mem_inter.mp he
    have hEnd : g.a e ∈ A ∨ g.b e ∈ A := by
      rcases Contraction.mem_cut.mp hcut with h|h
      · exact Or.inl (hCA h.1)
      · exact Or.inr (hCA h.1)
    have hne := hm.reaches hj A ha.symm hJ hEnd
    rw [hemp] at hne
    exact not_nonempty_empty hne
  simp [rates,mass_ind,hC]

include hr hΔ hp ht in
lemma forest_near_bound {J : Finset E} (hj : Join g T J) (hm : Minimal g T J)
    (h0 : opt-Δ ≤ affine g l U p (ind J))
    (hopt : opt ≤ score g l U c J) :
    opt ≤ nearValue g l U p c Δ (ind J) := by
  have hsum : nearValue g l U p c Δ (ind J) =
      affine g l U p (ind J) + ∑ A ∈ U, gain U p c Δ (rates g (ind J)) A := by
    unfold nearValue affine gain
    simp only [sub_mul,sum_sub_distrib]
    ring
  by_cases h : ∃ A ∈ U, Fixed U p Δ A ∧ rates g (ind J) A < 0
  · obtain ⟨A,hA,hfix,hmiss⟩ := h
    have hh := gain_missed hr hΔ hp (rates g (ind J)) hfix
      (fun C _ hCA => missed_descendant hj hm (ht A hA) hCA.le hmiss)
      (fun C _ => rate_ge_neg J C)
    linarith
  · push_neg at h
    have hh := gain_not_missed hr hΔ hp (rates g (ind J)) h
      (fun C hC => rate_gap hj (ht C hC))
    rcases hh with h|h
    · unfold score at hopt
      change ∑ A ∈ U, c A * max (mass (ind J) (g.cut A)-2) 0 ≤
        ∑ A ∈ U, pick U p c Δ (rates g (ind J)) A * rates g (ind J) A at h
      unfold nearValue affine
      linarith
    · linarith

include hr hΔ hp lam ht hl hf in
/-- The actual near-box inequality, for every rational fractional
T-join. The starting gap is represented by its lower bound on every
affine forest value, and OPT by its lower bound on discounted scores. -/
theorem nearbox_fractional [Fintype V] (J₀ : Finset E) (hJ₀ : Join g T J₀)
    (hstart : ∀ J, Join g T J → opt-Δ ≤ affine g l U p (ind J))
    (hopt : ∀ J, Join g T J → opt ≤ score g l U c J)
    (z : E → ℚ) (hz : EJ.Feas g T z) :
    opt ≤ nearValue g l U p c Δ z := by
  have hsub : varying U p c Δ ⊆ U := filter_subset _ _
  have hlam : ∀ A ∈ varying U p c Δ, ∀ B ∈ varying U p c Δ,
      A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := fun A hA B hB => lam A (hsub hA) B (hsub hB)
  have ht' : ∀ A ∈ varying U p c Δ, Disjoint T A := fun A hA => ht A (hsub hA)
  have hw : ∀ A ∈ varying U p c Δ, 0 ≤ newToll U p c Δ A :=
    fun A hA => sub_nonneg.mpr (mem_filter.mp hA).2.le
  obtain ⟨J,hJ,hmin⟩ := optimal_join hJ₀ (newLen_nn hΔ hp hl) hw
  have hb := TwinStep.best_le_fractional hlam ht' (newLen_free hΔ hp lam hf)
    (newLen_nn hΔ hp hl) hw hJ hz
  have hnear := forest_near_bound hr hΔ hp ht hJ.1 hmin (hstart J hJ.1) (hopt J hJ.1)
  rw [nearValue_energy hr hΔ hp] at hnear ⊢
  exact hnear.trans (sub_le_sub_right hb _)

end PCTSP.ProjectedBoxV12
