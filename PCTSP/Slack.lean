module

public import PCTSP.Oracle
public import PCTSP.Eliminate

@[expose] public section

/-!
# The cost of losing free interiors

The price LP is bounded and attains its maximum even with no free
interiors. Making a family of connecting edges free changes the cost of
any integral outcome by at most their total length, giving the additive
gap. The sharp example is developed on a labelled graph.
-/

namespace PCTSP.Recovery
open Finset Model Eliminate
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]
  {g : Graph V E} {T : Finset V} {J D : Finset E} {l : E → ℚ}
  {U : Finset (Finset V)} {d : Finset V → ℚ}

private theorem price_poly (g : Graph V E) (T : Finset V) (l : E → ℚ)
    (U : Finset (Finset V)) (d : Finset V → ℚ) :
    Poly (fun p t => PriceFeasible g T l U d univ (-t) p) := by
  classical
  apply Poly.conj
  · unfold Pricing.box
    apply Poly.all
    intro A
    apply Poly.imp
    apply Poly.conj
    · refine Poly.row ⟨fun S => if S = A then 1 else 0,0,0⟩ ?_
      intro p t
      simp [eval,ite_mul]
    · refine Poly.row ⟨fun S => if S = A then -1 else 0,0,2 * d A⟩ ?_
      intro p t
      simp [eval,ite_mul]
  · apply Poly.all
    intro j
    apply Poly.imp
    refine Poly.row ⟨fun S => if S ∈ U then (passages g T S j : ℚ) - 1 else 0,
      1,length g T l j⟩ ?_
    intro p t
    have ha : Pricing.lin (passages g T) p U j =
        ∑ S ∈ U, ((passages g T S j : ℚ) - 1) * p S := by
      exact sum_congr rfl fun _ _ => mul_comm _ _
    simp only [affine, ha, eval, ite_mul, zero_mul, one_mul, ← sum_filter,
      filter_mem_eq_inter, univ_inter]
    constructor <;> intro h <;> linarith

/-- Attainment of the affine price optimum does not use free interiors. -/
theorem price_max (hj : Join g T J) (hl : ∀ e, 0 ≤ l e)
    (hd : ∀ S ∈ U, 0 ≤ d S) (ht : ∀ S ∈ U, Disjoint T S) :
    ∃ ξ, PriceValue g T l U d univ ξ := by
  have init : PriceFeasible g T l U d univ (-0) (fun _ => 0) := by
    refine ⟨fun S hs => ⟨le_rfl, mul_nonneg (by norm_num) (hd S hs)⟩, ?_⟩
    intro j _
    simp only [affine, length, cost_ind, Pricing.lin, zero_mul, sum_const_zero, add_zero, neg_zero]
    exact sum_nonneg fun e _ => hl e
  have hb : ∃ z, ∀ t, (∃ p, PriceFeasible g T l U d univ (-t) p) → z ≤ t := by
    refine ⟨-score g l U d J,?_⟩
    rintro t ⟨p,hp⟩
    let j : JoinSpace g T := ⟨J,hj⟩
    exact neg_le.mp ((hp.2 j (subset_univ _)).trans (weak_dual ht hp.1 j))
  obtain ⟨t,⟨p,hp⟩,hmin⟩ := (price_poly g T l U d).min ⟨0,_,init⟩ hb
  refine ⟨-t,⟨p,hp⟩,?_⟩
  intro η q hq
  have h := hmin (-η) ⟨q,by simpa using hq⟩
  exact le_neg.mp h

/-- Quantitative loss without free interiors, for any choice of
connecting labels D (including labels shared by many regions). -/
theorem price_slack (hj : Join g T J) (hl : ∀ e, 0 ≤ l e)
    (hd : ∀ S ∈ U, 0 ≤ d S) (ht : ∀ S ∈ U, Disjoint T S)
    (hne : ∀ C ∈ U, C.Nonempty)
    (hlam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hconn : ∀ C ∈ U, ∀ S ⊂ C, S.Nonempty →
      ∃ e ∈ D ∩ g.cut S, g.a e ∈ C ∧ g.b e ∈ C) :
    ∃ K ξ, Best g T l U d K ∧ PriceValue g T l U d univ ξ ∧
      0 ≤ score g l U d K - ξ ∧ score g l U d K - ξ ≤ ∑ e ∈ D, l e := by
  classical
  let l' : E → ℚ := fun e => if e ∈ D then 0 else l e
  have hf : Contraction.FreeInterior g U l' := by
    intro C hc S hs hn
    obtain ⟨e,he,ha,hb⟩ := hconn C hc S hs hn
    exact ⟨e,(mem_inter.mp he).2,ha,hb,ite_eq_left (mem_inter.mp he).1⟩
  have hl' : ∀ e, 0 ≤ l' e := by
    intro e
    unfold l'
    split
    · exact le_rfl
    exact hl _
  obtain ⟨ex⟩ := Contraction.exchange hne hlam ht hl' (Contraction.lift_of_free hlam hf)
  letI : Nonempty (JoinSpace g T) := ⟨⟨J,hj⟩⟩
  obtain ⟨j,p,hbox,hprice⟩ := Pricing.minmax (cap := fun A => 2 * d A)
    (fun A ha => mul_nonneg (by norm_num) (hd A ha)) ex
  obtain ⟨K,hK,_⟩ := optimal_join hj hl hd
  obtain ⟨ξ,hξ⟩ := price_max hj hl hd ht
  have hfeas : PriceFeasible g T l U d univ (score g l' U d j.val) p := by
    refine ⟨hbox,?_⟩
    intro x _
    rw [score_eq g l' d (fun A h => (ht A h).symm) j]
    refine (hprice x).trans (add_le_add ?_ le_rfl)
    rw [length,length,cost_ind,cost_ind]
    exact sum_le_sum fun e _ => by unfold l'; split; exact hl _; exact le_rfl
  refine ⟨K,ξ,hK,hξ,?_,?_⟩
  · obtain ⟨q,hq⟩ := hξ.1
    let k : JoinSpace g T := ⟨K,hK.1⟩
    exact sub_nonneg.mpr ((hq.2 k (subset_univ _)).trans (weak_dual ht hq.1 k))
  have hle : score g l U d j.val ≤ score g l' U d j.val + ∑ e ∈ D, l e := by
    have ht' : ∑ e ∈ j.val, l e = ∑ e ∈ j.val, l' e + ∑ e ∈ j.val ∩ D, l e := by
      rw [← filter_mem_eq_inter, sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun e _ => by by_cases h : e ∈ D <;> simp [l',h]
    have hsub : (∑ e ∈ j.val ∩ D, l e) ≤ ∑ e ∈ D, l e :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun e _ _ => hl e)
    unfold score
    rw [cost_ind,cost_ind,ht']
    linarith only [hsub]
  linarith only [hK.2 j.val j.property, hle, hξ.2 _ _ hfeas]

end PCTSP.Recovery

