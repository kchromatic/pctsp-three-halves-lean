module

public import PCTSP.RealDiscountedV6
public import PCTSP.Slack

@[expose] public section

/-! Appendix A.1 of the revised manuscript. The rational pricing theorem
already gives a saddle point. The weak-duality bound works for arbitrary
real prices, and nonnegative lengths/prices mean that edge multiplicities
cannot create a lower affine optimum than a join edge set. -/
namespace PCTSP.DiscountedV6
open Finset Model Interpolation Recovery
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Graph V E} {T : Finset V} {U : Finset (Finset V)} {J : Finset E}
    {l : E → ℚ} {w : Finset V → ℚ}

def mult (J : Finset E) (e : E) : ℕ := if e ∈ J then 1 else 0

def RealPriceBox (U : Finset (Finset V)) (w : Finset V → ℚ) (q : Finset V → ℝ) : Prop :=
  ∀ C ∈ U, 0 ≤ q C ∧ q C ≤ 2 * (w C : ℝ)

noncomputable def realAffine (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (q : Finset V → ℝ) (n : E → ℕ) : ℝ :=
  (∑ e, (l e : ℝ) * n e) + ∑ C ∈ U, q C * (((∑ e ∈ g.cut C, n e : ℕ) : ℝ) / 2 - 1)

omit [Fintype V] [Fintype E] in
lemma mult_sum (J D : Finset E) : (∑ e ∈ D, mult J e) = (J ∩ D).card := by
  simp [mult,Finset.sum_boole,inter_comm]

omit [Fintype V] [Fintype E] in
lemma mult_cast (J : Finset E) (e : E) : (mult J e : ℚ) = ind J e := by
  by_cases h : e ∈ J <;> simp [mult,ind,h]

omit [Fintype V] in
theorem mult_join (hj : Join g T J) : MultiJoin g T (mult J) := by
  intro v
  rw [mult_sum]
  exact hj {v}

omit [Fintype V] in
lemma affine_cast (q : Finset V → ℚ) (j : JoinSpace g T) (ht : ∀ C ∈ U, Disjoint T C) :
    realAffine g l U (fun C => (q C : ℝ)) (mult j.val) =
      (Recovery.affine g T l U q j : ℝ) := by
  rw [realAffine,Recovery.affine,length,Pricing.lin,Rat.cast_add,cost,Rat.cast_sum,Rat.cast_sum]
  congr 1
  · apply sum_congr rfl
    intro e _
    rw [Rat.cast_mul,← mult_cast,Rat.cast_natCast]
  · apply sum_congr rfl
    intro C hC
    rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_natCast,mult_sum]
    have h := twice_passages j (ht C hC).symm
    rw [mass_ind] at h
    have hh : ((j.val ∩ g.cut C).card : ℝ) =
        2 * (passages g T C j : ℝ) := by exact_mod_cast h
    rw [hh]
    ring

omit [Fintype V] [DecidableEq E] in
lemma affine_mono {q : Finset V → ℝ} {a b : E → ℕ}
    (hl : ∀ e, 0 ≤ l e) (hq : ∀ C ∈ U, 0 ≤ q C) (h : ∀ e, a e ≤ b e) :
    realAffine g l U q a ≤ realAffine g l U q b := by
  unfold realAffine
  apply add_le_add
  · apply sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h e)) (by exact_mod_cast hl e)
  · apply sum_le_sum
    intro C hC
    apply mul_le_mul_of_nonneg_left _ (hq C hC)
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (sum_le_sum (fun e _ => h e) : ∑ e ∈ g.cut C, a e ≤ ∑ e ∈ g.cut C, b e)

omit [Fintype V] in
lemma real_weak_dual {q : Finset V → ℝ} (hq : RealPriceBox U w q) :
    realAffine g l U q (mult J) ≤ (score g l U w J : ℝ) := by
  change _ ≤ (energy g l U w (ind J) : ℝ)
  rw [realEnergy_cast,realAffine,realEnergy]
  apply add_le_add
  · apply le_of_eq
    apply sum_congr rfl
    intro e _
    rw [← mult_cast,Rat.cast_natCast]
  · apply sum_le_sum
    intro C hC
    have hm : ((∑ e ∈ g.cut C, mult J e : ℕ) : ℝ) =
        ∑ e ∈ g.cut C, (ind J e : ℝ) := by
      push_cast
      apply sum_congr rfl
      intro e _
      rw [← mult_cast,Rat.cast_natCast]
    rw [hm]
    let a : ℝ := (∑ e ∈ g.cut C, (ind J e : ℝ)) - 2
    have h : (∑ e ∈ g.cut C, (ind J e : ℝ)) / 2 - 1 = a / 2 := by dsimp [a]; ring
    rw [h]
    change q C * (a / 2) ≤ (w C : ℝ) * max a 0
    by_cases ha : 0 ≤ a
    · rw [max_eq_left ha]
      have h := mul_le_mul_of_nonneg_right (hq C hC).2 (div_nonneg ha (by norm_num : (0 : ℝ) ≤ 2))
      linarith only [h]
    · rw [max_eq_right (not_le.mp ha).le,mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hq C hC).1 (div_nonpos_of_nonpos_of_nonneg (not_le.mp ha).le (by norm_num))

omit [Fintype V] in
/-- Every real price vector in the box has an affine minimizing forest.
This is a finite minimization statement, not an assertion about runtime. -/
theorem affine_forest {q : Finset V → ℝ} (hq : RealPriceBox U w q)
    (hl : ∀ e, 0 ≤ l e) (hj : Join g T J) :
    ∃ Q, Join g T Q ∧ Model.Minimal g T Q ∧
      ∀ n, MultiJoin g T n → realAffine g l U q (mult Q) ≤ realAffine g l U q n := by
  classical
  let F := (univ : Finset (Finset E)).filter (Join g T)
  obtain ⟨K,hK,hmin⟩ := F.exists_min_image (fun K => realAffine g l U q (mult K))
    ⟨J,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨Q,hsub,hQ,hQmin⟩ := TwinStep.cycle_prune (mem_filter.mp hK).2
  refine ⟨Q,hQ,hQmin,?_⟩
  intro n hn
  have he (e : E) : mult Q e ≤ mult K e := by
    unfold mult
    by_cases h : e ∈ Q
    · simp [h,hsub h]
    · simp [h]
  have hs : paritySupport n ∈ F := mem_filter.mpr ⟨mem_univ _,paritySupport_join hn⟩
  have hp (e : E) : mult (paritySupport n) e ≤ n e := by
    unfold mult
    by_cases h : e ∈ paritySupport n
    · rw [ite_eq_left h]
      have hh := (mem_filter.mp h).2
      omega
    · simp [h]
  exact (affine_mono hl (fun C hC => (hq C hC).1) he).trans
    ((hmin _ hs).trans (affine_mono hl (fun C hC => (hq C hC).1) hp))

omit [Fintype V] in
/-- Exact real-price minimax theorem. The maximizing price vector can
be chosen rational; its affine minimum over multiset joins equals the
discounted optimum, witnessed by the same forest. Every competing real
price vector has affine value no greater than this at that forest. -/
theorem real_price_saddle
    (hne : ∀ C ∈ U, C.Nonempty)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) (hj : Join g T J) :
    ∃ Q, Best g T l U w Q ∧ Model.Minimal g T Q ∧
      ∃ q : Finset V → ℚ, RealPriceBox U w (fun C => (q C : ℝ)) ∧
        realAffine g l U (fun C => (q C : ℝ)) (mult Q) = (score g l U w Q : ℝ) ∧
        (∀ n, MultiJoin g T n →
          (score g l U w Q : ℝ) ≤ realAffine g l U (fun C => (q C : ℝ)) n) ∧
        (∀ p : Finset V → ℝ, RealPriceBox U w p →
          realAffine g l U p (mult Q) ≤ (score g l U w Q : ℝ)) := by
  classical
  letI : Nonempty (JoinSpace g T) := ⟨⟨J,hj⟩⟩
  obtain ⟨ex⟩ := Contraction.exchange hne lam ht hl (Contraction.lift_of_free lam hf)
  obtain ⟨j,q,hbox,hprice⟩ := Pricing.minmax (cap := fun C => 2 * w C)
    (fun C hC => mul_nonneg (by norm_num) (hw C hC)) ex
  obtain ⟨Q,hQ,hQm⟩ := optimal_join j.property hl hw
  have hb : RealPriceBox U w (fun C => (q C : ℝ)) := by
    intro C hC
    refine ⟨(Rat.cast_nonneg (K := ℝ)).mpr (hbox C hC).1,?_⟩
    simpa only [Rat.cast_mul,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (hbox C hC).2
  have hprice' (X : JoinSpace g T) :
      (score g l U w Q : ℝ) ≤ realAffine g l U (fun C => (q C : ℝ)) (mult X.val) := by
    rw [affine_cast q X ht]
    apply (Rat.cast_le (K := ℝ)).mpr
    apply (hQ.2 j.val j.property).trans
    rw [score_eq g l w (fun A h => (ht A h).symm) j]
    exact hprice X
  refine ⟨Q,hQ,hQm,q,hb,le_antisymm (real_weak_dual hb) (hprice' ⟨Q,hQ.1⟩),?_,?_⟩
  · intro n hn
    let X : JoinSpace g T := ⟨paritySupport n,paritySupport_join hn⟩
    apply (hprice' X).trans
    apply affine_mono hl (fun C hC => (hb C hC).1)
    intro e
    unfold X mult
    by_cases h : e ∈ paritySupport n
    · rw [ite_eq_left h]
      have hh := (mem_filter.mp h).2
      omega
    · simp [h]
  · intro p hp
    exact real_weak_dual hp

omit [Fintype V] in
lemma affine_expanded (q : Finset V → ℝ) (j : JoinSpace g T) (ht : ∀ C ∈ U, Disjoint T C) :
    realAffine g l U q (mult j.val) =
      (length g T l j : ℝ) + ∑ C ∈ U, q C * ((passages g T C j : ℝ) - 1) := by
  rw [realAffine,length,cost,Rat.cast_sum]
  congr 1
  · apply sum_congr rfl
    intro e _
    rw [Rat.cast_mul,← mult_cast,Rat.cast_natCast]
  · apply sum_congr rfl
    intro C hC
    rw [mult_sum]
    have h := twice_passages j (ht C hC).symm
    rw [mass_ind] at h
    have hh : ((j.val ∩ g.cut C).card : ℝ) =
        2 * (passages g T C j : ℝ) := by exact_mod_cast h
    rw [hh]
    ring

open Eliminate

/-- Rational rows for the price LP are still satisfied whenever a real
price vector has affine value at least the claimed bound. -/
theorem real_price_safe {q : Finset V → ℝ} {η : ℝ}
    (ht : ∀ C ∈ U, Disjoint T C) (hq : RealPriceBox U w q)
    (hval : ∀ n, MultiJoin g T n → η ≤ realAffine g l U q n) :
    Safe q (-η) (fun p t => PriceFeasible g T l U w univ (-t) p) := by
  classical
  have hbox : Safe q (-η) (fun p _ => Pricing.box U (fun C => 2 * w C) p) := by
    unfold Pricing.box
    apply Safe.all
    intro C
    apply Safe.imp
    intro hC
    apply Safe.conj
    · exact Safe.coord_nn (y := q) C (hq C hC).1
    · refine Safe.row ⟨fun S => if S = C then -1 else 0,0,2 * w C⟩ (fun p t => ?_) ?_
      · simp [eval,ite_mul]
      · simp [evalExt,apply_ite Rat.cast,ite_mul]
        linarith only [(hq C hC).2]
  have hrows : Safe q (-η) (fun p t => ∀ j : JoinSpace g T, j.val ⊆ univ → -t ≤ affine g T l U p j) := by
    apply Safe.all
    intro j
    apply Safe.imp
    intro _
    refine Safe.row ⟨fun S => if S ∈ U then (passages g T S j : ℚ) - 1 else 0,1,length g T l j⟩
      (fun p t => ?_) ?_
    · have ha : Pricing.lin (passages g T) p U j =
          ∑ S ∈ U, ((passages g T S j : ℚ) - 1) * p S := by
        exact sum_congr rfl fun _ _ => mul_comm _ _
      simp only [affine,ha,eval,ite_mul,zero_mul,one_mul,← sum_filter,
        filter_mem_eq_inter,univ_inter]
      constructor <;> intro k <;> linarith
    · have hh := hval (mult j.val) (mult_join j.property)
      rw [affine_expanded q j ht] at hh
      simp only [evalExt,apply_ite Rat.cast,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one,Rat.cast_zero,
        ite_mul,zero_mul,one_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
      have he : (∑ S ∈ U, ((passages g T S j : ℝ) - 1) * q S) =
          ∑ S ∈ U, q S * ((passages g T S j : ℝ) - 1) :=
        sum_congr rfl fun _ _ => mul_comm _ _
      rw [he]
      linarith only [hh]
  exact (hbox.conj hrows).congr (fun _ _ => by rfl)

/-- The real maximum of affine lower bounds over the box, with the
inner minimum taken over arbitrary multiset joins. -/
def RealPriceValue (g : Graph V E) (T : Finset V) (l : E → ℚ)
    (U : Finset (Finset V)) (w : Finset V → ℚ) (ξ : ℝ) : Prop :=
  (∃ q, RealPriceBox U w q ∧ ∀ n, MultiJoin g T n → ξ ≤ realAffine g l U q n) ∧
  ∀ η q, RealPriceBox U w q → (∀ n, MultiJoin g T n → η ≤ realAffine g l U q n) → η ≤ ξ

/-- Even without free interiors, the optimal rational price bound is
the optimum among all real prices. -/
theorem price_value_real {ξ : ℚ} (hξ : PriceValue g T l U w univ ξ)
    (hl : ∀ e, 0 ≤ l e) (ht : ∀ C ∈ U, Disjoint T C) :
    RealPriceValue g T l U w (ξ : ℝ) := by
  obtain ⟨p,hp⟩ := hξ.1
  have hb : RealPriceBox U w (fun C => (p C : ℝ)) := by
    intro C hC
    refine ⟨(Rat.cast_nonneg (K := ℝ)).mpr (hp.1 C hC).1,?_⟩
    simpa only [Rat.cast_mul,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (hp.1 C hC).2
  constructor
  · refine ⟨_,hb,?_⟩
    intro n hn
    let j : JoinSpace g T := ⟨paritySupport n,paritySupport_join hn⟩
    have h : (ξ : ℝ) ≤ realAffine g l U (fun C => (p C : ℝ)) (mult j.val) := by
      rw [affine_cast _ _ ht]
      exact (Rat.cast_le (K := ℝ)).mpr (hp.2 j (subset_univ _))
    apply h.trans
    apply affine_mono hl (fun C hC => (hb C hC).1)
    intro e
    unfold j mult
    by_cases h : e ∈ paritySupport n
    · rw [ite_eq_left h]
      have hh := (mem_filter.mp h).2
      omega
    · simp [h]
  · intro η q hq hval
    have hs := real_price_safe ht hq hval
    have hb' : ∀ t, (∃ p' : Finset V → ℚ, PriceFeasible g T l U w univ (-t) p') → -ξ ≤ t := by
      rintro t ⟨p',hp'⟩
      linarith only [hξ.2 (-t) p' hp']
    have hh := hs.transfer (z := -ξ) ⟨-ξ,p,by simpa using hp⟩ hb'
    rw [Rat.cast_neg] at hh
    linarith

/-- Appendix A.2 with real prices and multiset joins on the affine
side, and a forest optimizing the original discounted objective. -/
theorem price_slack_real {D : Finset E}
    (hj : Join g T J) (hl : ∀ e, 0 ≤ l e)
    (hw : ∀ C ∈ U, 0 ≤ w C) (ht : ∀ C ∈ U, Disjoint T C)
    (hne : ∀ C ∈ U, C.Nonempty)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hconn : ∀ C ∈ U, ∀ S ⊂ C, S.Nonempty →
      ∃ e ∈ D ∩ g.cut S, g.a e ∈ C ∧ g.b e ∈ C) :
    ∃ (Q : Finset E) (ξ : ℚ), Best g T l U w Q ∧ Model.Minimal g T Q ∧
      RealPriceValue g T l U w (ξ : ℝ) ∧
      0 ≤ score g l U w Q - ξ ∧ score g l U w Q - ξ ≤ ∑ e ∈ D, l e ∧
      ∀ n, MultiJoin g T n → score g l U w Q ≤ energy g l U w (counts n) := by
  obtain ⟨K,ξ,hK,hξ,hlo,hhi⟩ := Recovery.price_slack hj hl hw ht hne lam hconn
  obtain ⟨Q,hQ,hQm⟩ := optimal_join hK.1 hl hw
  have heq : score g l U w Q = score g l U w K :=
    le_antisymm (hQ.2 K hK.1) (hK.2 Q hQ.1)
  refine ⟨Q,ξ,hQ,hQm,price_value_real hξ hl ht,by rwa [heq],by rwa [heq],?_⟩
  intro n hn
  obtain ⟨L,hL,_,_,hcost⟩ := multiset_forest hn hl hw
  exact (hQ.2 L hL).trans hcost

end PCTSP.DiscountedV6
