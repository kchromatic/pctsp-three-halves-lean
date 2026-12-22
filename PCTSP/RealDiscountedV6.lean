module

public import PCTSP.TwinRound
public import PCTSP.RealMixed

@[expose] public section

/-! Section 6, real as well as rational fractional joins.  The old
discounted-join theorem is over rational coordinates.  Rational
Fourier–Motzkin elimination transfers the epigraph lower bound to real
coordinates, without a rationality hypothesis on the comparison vector. -/
namespace PCTSP.DiscountedV6
open Finset Model Interpolation Eliminate
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

def RealFeas (g : Graph V E) (T : Finset V) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ S, oddCut T S → 1 ≤ ∑ e ∈ g.cut S, x e

noncomputable def realEnergy (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (x : E → ℝ) : ℝ :=
  (∑ e, (l e : ℝ) * x e) + ∑ C ∈ U, (w C : ℝ) * max ((∑ e ∈ g.cut C, x e) - 2) 0

/-- Extra coordinates are epigraph slacks. Coordinates for sets outside
U are immaterial. -/
abbrev Point (V E : Type) := E ⊕ Finset V → ℚ
def edge (q : Point V E) (e : E) := q (.inl e)
def slack (q : Point V E) (C : Finset V) := q (.inr C)

def LinFeas (g : Graph V E) (T : Finset V) (U : Finset (Finset V)) (q : Point V E) : Prop :=
  EJ.Feas g T (edge q) ∧ (∀ C ∈ U, 0 ≤ slack q C) ∧
  (∀ C ∈ U, mass (edge q) (g.cut C) - 2 ≤ slack q C)

def linCost (l : E → ℚ) (U : Finset (Finset V)) (w : Finset V → ℚ) (q : Point V E) :=
  cost l (edge q) + ∑ C ∈ U, w C * slack q C

noncomputable def realPoint (g : Graph V E) (x : E → ℝ) : E ⊕ Finset V → ℝ :=
  Sum.elim x (fun C => max ((∑ e ∈ g.cut C, x e) - 2) 0)

variable {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
    {l : E → ℚ} {w : Finset V → ℚ} {x : E → ℝ} {u : ℝ}

omit [DecidableEq E] in
private theorem cut (S : Finset V) (hc : 1 ≤ ∑ e ∈ g.cut S, x e) :
    Safe (realPoint g x) u (fun q _ => 1 ≤ mass (edge q) (g.cut S)) := by
  classical
  refine Safe.row ⟨Sum.elim (fun e => if e ∈ g.cut S then 1 else 0)
    (fun _ => 0),0,-1⟩ (fun q t => ?_) ?_
  · rw [eval,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,ite_mul,zero_mul,one_mul,sum_const_zero,
      add_zero,zero_add,← sum_filter,filter_mem_eq_inter,univ_inter]
    unfold mass edge
    constructor <;> intro h <;> linarith
  · rw [evalExt,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,realPoint,apply_ite Rat.cast,Rat.cast_zero,
      Rat.cast_one,Rat.cast_neg,ite_mul,zero_mul,one_mul,sum_const_zero,add_zero,
      zero_add,← sum_filter,filter_mem_eq_inter,univ_inter]
    linarith only [hc]

omit [DecidableEq E] in
private theorem slack_row (C : Finset V) :
    Safe (realPoint g x) u (fun q _ => mass (edge q) (g.cut C) - 2 ≤ slack q C) := by
  classical
  refine Safe.row ⟨Sum.elim (fun e => if e ∈ g.cut C then -1 else 0)
    (fun S => if S = C then 1 else 0),0,2⟩ (fun q t => ?_) ?_
  · rw [eval,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,ite_mul,zero_mul,one_mul,neg_mul,
      neg_one_mul,Finset.sum_ite_eq',mem_univ,ite_true,← sum_filter,sum_neg_distrib,
      filter_mem_eq_inter,univ_inter,add_zero,zero_add]
    unfold mass edge slack
    constructor <;> intro h <;> linarith
  · rw [evalExt,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,realPoint,apply_ite Rat.cast,Rat.cast_zero,
      Rat.cast_one,Rat.cast_neg,Rat.cast_ofNat,ite_mul,zero_mul,one_mul,neg_mul,
      neg_one_mul,Finset.sum_ite_eq',mem_univ,ite_true,← sum_filter,sum_neg_distrib,
      filter_mem_eq_inter,univ_inter,add_zero,zero_add]
    linarith only [le_max_left ((∑ e ∈ g.cut C, x e) - 2) 0]

omit [DecidableEq E] in
theorem feasible_ext (h : RealFeas g T x) :
    Safe (realPoint g x) u (fun q _ => LinFeas g T U q) := by
  have he : Safe (realPoint g x) u (fun q _ => ∀ e, 0 ≤ edge q e) :=
    Safe.all fun e => Safe.coord_nn (y := realPoint g x) (.inl e) (h.1 e)
  have hc : Safe (realPoint g x) u (fun q _ =>
      ∀ S, oddCut T S → 1 ≤ mass (edge q) (g.cut S)) := by
    apply Safe.all
    intro S
    exact Safe.imp fun hS => cut S (h.2 S hS)
  have hs : Safe (realPoint g x) u (fun q _ => ∀ C ∈ U, 0 ≤ slack q C) := by
    apply Safe.all
    intro C
    exact Safe.imp fun _ => Safe.coord_nn (y := realPoint g x) (.inr C)
      (le_max_right ((∑ e ∈ g.cut C, x e) - 2) 0)
  have hd : Safe (realPoint g x) u (fun q _ => ∀ C ∈ U,
      mass (edge q) (g.cut C) - 2 ≤ slack q C) := by
    apply Safe.all
    intro C
    exact Safe.imp fun _ => slack_row C
  exact ((he.conj hc).conj (hs.conj hd)).congr (fun _ _ => by rfl)

omit [DecidableEq E] in
theorem objective_ext (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (x : E → ℝ) :
    Safe (realPoint g x) (realEnergy g l U w x) (fun q t => linCost l U w q ≤ t) := by
  classical
  refine Safe.row ⟨Sum.elim (fun e => -l e) (fun C => if C ∈ U then -w C else 0),1,0⟩
    (fun q t => ?_) ?_
  · rw [eval,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,ite_mul,neg_mul,zero_mul,one_mul,add_zero,
      ← sum_filter,sum_neg_distrib,filter_mem_eq_inter,univ_inter]
    unfold linCost cost edge slack
    constructor <;> intro h <;> linarith
  · rw [evalExt,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,realPoint,apply_ite Rat.cast,Rat.cast_neg,
      Rat.cast_zero,Rat.cast_one,ite_mul,neg_mul,zero_mul,one_mul,add_zero,
      ← sum_filter,sum_neg_distrib,filter_mem_eq_inter,univ_inter,realEnergy]
    linarith

omit [DecidableEq E] [Fintype V] in
theorem energy_le_lin (q : Point V E) (hq : LinFeas g T U q)
    (hw : ∀ C ∈ U, 0 ≤ w C) : energy g l U w (edge q) ≤ linCost l U w q := by
  unfold energy linCost
  apply add_le_add_right
  apply sum_le_sum
  intro C hC
  exact mul_le_mul_of_nonneg_left (max_le (hq.2.2 C hC) (hq.2.1 C hC)) (hw C hC)

/-- A single rational forest optimizer dominates every real feasible
vector, not only the rational ones. -/
theorem real_rounding (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (hx : RealFeas g T x) :
    ∃ J, Best g T l U w J ∧ Model.Minimal g T J ∧
      ∀ y, RealFeas g T y → (score g l U w J : ℝ) ≤ realEnergy g l U w y := by
  have cover : EJ.Covers g T (univ : Finset E) := by
    intro S h
    rw [univ_inter]
    by_contra hn
    have hh := hx.2 S h
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, sum_empty] at hh
    norm_num at hh
  obtain ⟨Q,_,hj⟩ := EJ.prune cover
  obtain ⟨J,hJ,hmin⟩ := optimal_join hj hl hw
  refine ⟨J,hJ,hmin,?_⟩
  intro y hy
  let q : Point V E := Sum.elim (ind J) (fun C => max (mass (ind J) (g.cut C) - 2) 0)
  have hq : LinFeas g T U q := by
    have h := admissible_ind hJ.1
    exact ⟨⟨fun e => (h.1 e).1,h.2⟩,fun C _ => le_max_right _ _,fun C _ => le_max_left _ _⟩
  have hsafe := (feasible_ext (U := U) (x := y) (u := realEnergy g l U w y) hy).conj
    (objective_ext g l U w y)
  apply hsafe.transfer ⟨linCost l U w q,q,hq,le_rfl⟩
  rintro t ⟨p,hp,hpt⟩
  exact (TwinStep.best_le_fractional lam ht hf hl hw hJ hp.1).trans
    ((energy_le_lin p hp hw).trans hpt)

/-- Degree parity for a multiset of labelled edges. The degree of a
loop is two, so ignoring loops in singleton cuts preserves its parity. -/
def MultiJoin (g : Graph V E) (T : Finset V) (n : E → ℕ) : Prop :=
  ∀ v, (∑ e ∈ g.cut {v}, n e) % 2 = (T ∩ {v}).card % 2

def paritySupport (n : E → ℕ) : Finset E := univ.filter fun e => n e % 2 = 1

omit [DecidableEq V] [Fintype V] [Fintype E] in
lemma card_filter_parity (n : E → ℕ) (D : Finset E) :
    (D.filter (fun e => n e % 2 = 1)).card % 2 = (∑ e ∈ D, n e) % 2 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D he ih =>
    rw [sum_insert he,filter_insert]
    by_cases h : n e % 2 = 1
    · rw [ite_eq_left h,card_insert_of_notMem (fun a => he (mem_filter.mp a).1)]
      omega
    · rw [ite_eq_right h]
      omega

omit [Fintype V] in
theorem paritySupport_join {n : E → ℕ} (hj : MultiJoin g T n) :
    Join g T (paritySupport n) := by
  apply Contraction.of_singletons
  intro v
  have he : paritySupport n ∩ g.cut {v} = (g.cut {v}).filter (fun e => n e % 2 = 1) := by
    ext e
    simp [paritySupport,and_comm]
  unfold Contraction.n
  rw [he,card_filter_parity]
  exact hj v

omit [Fintype V] in
theorem multiset_forest {n : E → ℕ} (hj : MultiJoin g T n)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) :
    ∃ J, Join g T J ∧ Model.Minimal g T J ∧ (∀ e, ind J e ≤ counts n e) ∧
      score g l U w J ≤ energy g l U w (counts n) := by
  obtain ⟨J,hsub,hj',hmin⟩ := TwinStep.cycle_prune (paritySupport_join hj)
  have he (e : E) : ind J e ≤ counts n e := by
    unfold ind counts
    by_cases h : e ∈ J
    · rw [ite_eq_left h]
      have hh := (mem_filter.mp (hsub h)).2
      exact_mod_cast (show 1 ≤ n e by omega)
    · rw [ite_eq_right h]
      exact Nat.cast_nonneg _
  refine ⟨J,hj',hmin,he,?_⟩
  apply add_le_add
  · exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (he e) (hl e)
  · apply sum_le_sum
    intro C hC
    apply mul_le_mul_of_nonneg_left _ (hw C hC)
    exact max_le_max (sub_le_sub (sum_le_sum (fun e _ => he e)) le_rfl) le_rfl

omit [Fintype V] [DecidableEq E] in
lemma realEnergy_cast (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (z : E → ℚ) :
    (energy g l U w z : ℝ) = realEnergy g l U w (fun e => (z e : ℝ)) := by
  simp [energy,realEnergy,cost,mass,Rat.cast_max,Rat.cast_sum,Rat.cast_sub,Rat.cast_ofNat]

omit [Fintype V] in
lemma realFeas_ind {J : Finset E} (hj : Join g T J) :
    RealFeas g T (fun e => (ind J e : ℝ)) := by
  have ha := admissible_ind hj
  refine ⟨fun e => (Rat.cast_nonneg (K := ℝ)).mpr (ha.1 e).1,fun S h => ?_⟩
  simpa only [mass,Rat.cast_one,Rat.cast_sum] using
    (Rat.cast_le (K := ℝ)).mpr (ha.2 S h)

/-- The optimal value equals the real fractional optimum, and allowing
edge multiplicities does not improve the integral optimum either. -/
theorem real_rounding_complete
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) (hx : RealFeas g T x) :
    ∃ J, Best g T l U w J ∧ Model.Minimal g T J ∧
      RealFeas g T (fun e => (ind J e : ℝ)) ∧
      realEnergy g l U w (fun e => (ind J e : ℝ)) = (score g l U w J : ℝ) ∧
      (∀ y, RealFeas g T y → (score g l U w J : ℝ) ≤ realEnergy g l U w y) ∧
      (∀ n, MultiJoin g T n → score g l U w J ≤ energy g l U w (counts n)) := by
  obtain ⟨J,hJ,hmin,hreal⟩ := real_rounding lam ht hf hl hw hx
  refine ⟨J,hJ,hmin,realFeas_ind hJ.1,(realEnergy_cast g l U w (ind J)).symm,hreal,?_⟩
  intro n hn
  obtain ⟨Q,hQ,_,_,hcost⟩ := multiset_forest hn hl hw
  exact (hJ.2 Q hQ).trans hcost

end PCTSP.DiscountedV6
