module

public import PCTSP.RealPricesV6
public import PCTSP.LPCertificateV6

@[expose] public section

/-! No free interiors are needed for the equality of the fractional
discounted optimum and the linear price optimum. -/
namespace PCTSP.DiscountedV6
open Finset Model Interpolation Eliminate Recovery
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Graph V E} {T : Finset V} {U : Finset (Finset V)} {J : Finset E}
    {l : E → ℚ} {w : Finset V → ℚ}

abbrev PriceRows (g : Graph V E) (T : Finset V) := (Finset V ⊕ Finset V) ⊕ JoinSpace g T

def priceRows (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) : PriceRows g T → Row (Finset V) :=
  Sum.elim (Sum.elim (fun C => ⟨fun S => if S = C then 1 else 0,0,0⟩)
    (fun C => ⟨fun S => if S = C then -1 else 0,0,if C ∈ U then 2 * w C else 0⟩))
    (fun j => ⟨fun S => if S ∈ U then (passages g T S j : ℚ) - 1 else 0,1,length g T l j⟩)

omit [Fintype V] in
lemma price_rows_iff (p : Finset V → ℚ) (t : ℚ) [Fintype (Finset V)] :
    (∀ j, 0 ≤ eval univ p t (priceRows g T l U w j)) ↔
      PriceFeasible g T l U w univ (-t) p ∧ (∀ C ∉ U, p C = 0) := by
  classical
  have lower (C : Finset V) : eval univ p t (priceRows g T l U w (.inl (.inl C))) = p C := by
    simp [priceRows,eval,ite_mul]
  have upper (C : Finset V) : eval univ p t (priceRows g T l U w (.inl (.inr C))) =
      -p C + (if C ∈ U then 2*w C else 0) := by
    simp [priceRows,eval,ite_mul]
  have join (j : JoinSpace g T) : eval univ p t (priceRows g T l U w (.inr j)) =
      t + affine g T l U p j := by
    have ha : Pricing.lin (passages g T) p U j =
        ∑ S ∈ U, ((passages g T S j : ℚ) - 1) * p S := by
      exact sum_congr rfl fun _ _ => mul_comm _ _
    simp only [priceRows,Sum.elim_inr,eval,ite_mul,zero_mul,one_mul,← sum_filter,
      filter_mem_eq_inter,univ_inter,affine,ha]
    ring
  constructor
  · intro h
    refine ⟨⟨fun C hC => ?_,fun j _ => ?_⟩,fun C hC => ?_⟩
    · have h1 := h (.inl (.inl C))
      have h2 := h (.inl (.inr C))
      rw [lower] at h1
      rw [upper,ite_eq_left hC] at h2
      exact ⟨h1,by change p C ≤ 2*w C; linarith⟩
    · have h' := h (.inr j)
      rw [join] at h'
      linarith
    · have h1 := h (.inl (.inl C))
      have h2 := h (.inl (.inr C))
      rw [lower] at h1
      rw [upper,ite_eq_right hC] at h2
      linarith
  · rintro ⟨⟨hbox,hj⟩,hout⟩ (⟨⟨C⟩|⟨C⟩⟩|j)
    · rw [lower]
      by_cases h : C ∈ U
      · exact (hbox C h).1
      · rw [hout C h]
    · rw [upper]
      by_cases h : C ∈ U
      · rw [ite_eq_left h]
        have hbb : p C ≤ 2*w C := (hbox C h).2
        linarith only [hbb]
      · rw [ite_eq_right h,hout C h]
        norm_num
    · rw [join]
      linarith only [hj j (subset_univ _)]

/-- A convex combination of join incidence vectors with weight one. -/
def averaged [Fintype (JoinSpace g T)] (μ : JoinSpace g T → ℚ) (e : E) :=
  ∑ j, μ j * ind j.val e

omit [Fintype V] in
lemma averaged_mass [Fintype (JoinSpace g T)] (μ : JoinSpace g T → ℚ) (D : Finset E) :
    mass (averaged μ) D = ∑ j, μ j * mass (ind j.val) D := by
  unfold averaged mass
  rw [sum_comm]
  simp [mul_sum]

omit [Fintype V] in
lemma averaged_cost [Fintype (JoinSpace g T)] (μ : JoinSpace g T → ℚ) :
    cost l (averaged μ) = ∑ j, μ j * length g T l j := by
  unfold cost averaged length
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [cost,mul_sum]
  apply sum_congr rfl
  intro e _
  ring

omit [Fintype V] in
lemma averaged_feas [Fintype (JoinSpace g T)] (μ : JoinSpace g T → ℚ)
    (hn : ∀ j, 0 ≤ μ j) (hs : ∑ j, μ j = 1) :
    EJ.Feas g T (averaged μ) := by
  refine ⟨fun e => sum_nonneg (fun j _ => mul_nonneg (hn j) ((admissible_ind j.property).1 e).1),?_⟩
  intro S h
  rw [averaged_mass,← hs]
  apply sum_le_sum
  intro j _
  exact le_mul_of_one_le_right (hn j) ((admissible_ind j.property).2 S h)

/-- Multipliers of the price LP produce a feasible fractional join of
discounted value at most the price optimum. -/
theorem fractional_le_price {ξ : ℚ}
    (hξ : PriceValue g T l U w univ ξ)
    (ht : ∀ C ∈ U, Disjoint T C) (hw : ∀ C ∈ U, 0 ≤ w C) :
    ∃ z, EJ.Feas g T z ∧ energy g l U w z ≤ ξ := by
  classical
  obtain ⟨p,hp⟩ := hξ.1
  let p' : Finset V → ℚ := fun C => if C ∈ U then p C else 0
  have hp' : PriceFeasible g T l U w univ ξ p' := by
    refine ⟨fun C hC => by simpa [p',hC] using hp.1 C hC,fun j hJ => ?_⟩
    have hh : affine g T l U p' j = affine g T l U p j := by
      unfold affine Pricing.lin
      congr 1
      exact sum_congr rfl fun C hC => by simp [p',hC]
    rw [hh]
    exact hp.2 j hJ
  have hinit : ∃ t p, ∀ j, 0 ≤ eval univ p t (priceRows g T l U w j) :=
    ⟨-ξ,p',(price_rows_iff p' (-ξ)).mpr ⟨by simpa using hp',fun C h => by simp [p',h]⟩⟩
  have hlower : ∀ t, (∃ p, ∀ j, 0 ≤ eval univ p t (priceRows g T l U w j)) → -ξ ≤ t := by
    rintro t ⟨q,hq⟩
    linarith only [hξ.2 (-t) q ((price_rows_iff q t).mp hq).1]
  obtain ⟨t,ht',hmin,r,hcomb,hzero,hb,hr⟩ :=
    labelled_cert (priceRows g T l U w) hinit ⟨-ξ,hlower⟩
  have htval : t = -ξ := le_antisymm (hmin _ ⟨p',(price_rows_iff p' (-ξ)).mpr
      ⟨by simpa using hp',fun C h => by simp [p',h]⟩⟩) (hlower _ ht')
  obtain ⟨f,hn,ha,hbr,hcr⟩ := hcomb
  let a : Finset V → ℚ := fun C => f (.inl (.inl C))
  let b : Finset V → ℚ := fun C => f (.inl (.inr C))
  let q : JoinSpace g T → ℚ := fun j => f (.inr j)
  have hbr' : r.b = ∑ j, q j := by
    simpa [priceRows,Fintype.sum_sum_type,q] using hbr
  have hcr' : r.c = (∑ C ∈ U, b C * (2*w C)) + ∑ j, q j * length g T l j := by
    simpa [priceRows,Fintype.sum_sum_type,b,q,mul_ite,← sum_filter] using hcr
  have hcoeff (C : Finset V) (hC : C ∈ U) :
      0 = a C - b C + ∑ j, q j * ((passages g T C j : ℚ) - 1) := by
    have hh := ha C
    rw [hzero C] at hh
    simpa [priceRows,Fintype.sum_sum_type,a,b,q,hC,mul_ite,eq_comm,sub_eq_add_neg] using hh
  let μ : JoinSpace g T → ℚ := fun j => q j / r.b
  have hμ : ∀ j, 0 ≤ μ j := fun j => div_nonneg (hn _) hb.le
  have hsum : ∑ j, μ j = 1 := by
    simp only [μ,← sum_div,← hbr',div_self (ne_of_gt hb)]
  let z := averaged μ
  have hfeas := averaged_feas μ hμ hsum
  refine ⟨z,hfeas,?_⟩
  have hcost : cost l z = ∑ j, q j * length g T l j / r.b := by
    rw [averaged_cost]
    apply sum_congr rfl
    intro j _
    unfold μ
    ring
  have hcd (C : Finset V) (hC : C ∈ U) :
      mass z (g.cut C) - 2 ≤ 2 * b C / r.b := by
    have hmass : mass z (g.cut C) = ∑ j, μ j * (2 * (passages g T C j : ℚ)) := by
      rw [averaged_mass]
      apply sum_congr rfl
      intro j _
      rw [twice_passages j (ht C hC).symm]
    have hdiff : mass z (g.cut C) - 2 =
        2 * ((∑ j, μ j * ((passages g T C j : ℚ) - 1))) := by
      rw [hmass]
      have hsum' : (∑ j, μ j * (2 * (passages g T C j : ℚ))) =
          2 * ∑ j, μ j * (passages g T C j : ℚ) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [hsum']
      simp only [mul_sub, mul_one, sum_sub_distrib, hsum]
    rw [hdiff]
    have he : (∑ j, μ j * ((passages g T C j : ℚ) - 1)) =
        (∑ j, q j * ((passages g T C j : ℚ) - 1)) / r.b := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by unfold μ; ring
    rw [he,← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hb).mpr
    linarith only [hcoeff C hC,hn (.inl (.inl C))]
  have hbound : energy g l U w z ≤
      (∑ C ∈ U, b C * (2*w C) / r.b) + (∑ j, q j * length g T l j / r.b) := by
    rw [energy,hcost,add_comm]
    apply add_le_add_left
    apply sum_le_sum
    intro C hC
    have hnn : 0 ≤ 2 * b C / r.b := div_nonneg (mul_nonneg (by norm_num) (hn _)) hb.le
    have hh := mul_le_mul_of_nonneg_left (max_le (hcd C hC) hnn) (hw C hC)
    exact hh.trans_eq (by ring)
  apply hbound.trans
  rw [← sum_div,← sum_div,← add_div,← hcr']
  rw [neg_div] at hr
  linarith only [hr,htval]

/-- The linear price value lower bounds every rational fractional
discounted join, with no free-interior assumption. -/
theorem price_le_fractional {ξ : ℚ} {z : E → ℚ}
    (hξ : PriceValue g T l U w univ ξ)
    (ht : ∀ C ∈ U, Disjoint T C) (hl : ∀ e, 0 ≤ l e)
    (hz : EJ.Feas g T z) : ξ ≤ energy g l U w z := by
  obtain ⟨p,hp⟩ := hξ.1
  obtain ⟨j,hj⟩ := Twins.twin_domination g T z hz.1 hz.2
    (reprice g l U p) (reprice_nonneg hl hp.1)
  have he := hp.2 j (subset_univ _)
  rw [affine_eq ht j] at he
  have hc : ξ ≤ cost (reprice g l U p) z - ∑ C ∈ U, p C :=
    he.trans (sub_le_sub_right hj _)
  apply hc.trans
  have htariff : cost (reprice g l U p) z =
      cost l z + ∑ C ∈ U, (p C / 2) * mass z (g.cut C) :=
    cost_tariff g l U (fun C => p C / 2) z
  rw [htariff,add_sub_assoc,← sum_sub_distrib,energy]
  apply add_le_add_right
  apply sum_le_sum
  intro C hC
  have hnn : 0 ≤ p C / 2 := div_nonneg (hp.1 C hC).1 (by norm_num)
  have hcap : p C / 2 ≤ w C := by
    have hh : p C ≤ 2*w C := (hp.1 C hC).2
    linarith
  have h := Pricing.slope_bound hnn hcap (a := mass z (g.cut C) - 2)
  calc
    p C / 2 * mass z (g.cut C) - p C = p C / 2 * (mass z (g.cut C) - 2) := by ring
    _ ≤ _ := h

/-- General fractional minimax identity, without free interiors. -/
theorem fractional_price_equality {ξ : ℚ}
    (hξ : PriceValue g T l U w univ ξ)
    (ht : ∀ C ∈ U, Disjoint T C) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) :
    RealPriceValue g T l U w (ξ : ℝ) ∧
      ∃ z, EJ.Feas g T z ∧ energy g l U w z = ξ ∧
        ∀ x, RealFeas g T x → (ξ : ℝ) ≤ realEnergy g l U w x := by
  obtain ⟨z,hz,hbound⟩ := fractional_le_price hξ ht hw
  have heq : energy g l U w z = ξ := le_antisymm hbound (price_le_fractional hξ ht hl hz)
  refine ⟨price_value_real hξ hl ht,z,hz,heq,?_⟩
  intro x hx
  let q : Point V E := Sum.elim z (fun C => max (mass z (g.cut C) - 2) 0)
  have hq : LinFeas g T U q := ⟨hz,fun C _ => le_max_right _ _,fun C _ => le_max_left _ _⟩
  have hs := (feasible_ext (U := U) (x := x) (u := realEnergy g l U w x) hx).conj
    (objective_ext g l U w x)
  apply hs.transfer ⟨linCost l U w q,q,hq,le_rfl⟩
  rintro t ⟨p,hp,hpt⟩
  exact (price_le_fractional hξ ht hl hp.1).trans ((energy_le_lin p hp hw).trans hpt)

end PCTSP.DiscountedV6
