module

public import PCTSP.QuotaCompleteV6
public import PCTSP.RealDiscountedV6

@[expose] public section

/-! The quota extension over arbitrary real fractional-join coordinates.
The rational epigraph system is transferred by rational Fourier–Motzkin
elimination, using the explicit even-cap rounding proof. -/
namespace PCTSP.RealQuotaV6
open Finset Model Eliminate Quota
open DiscountedV6 (RealFeas Point edge slack)
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

noncomputable def realEnergy (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (Q : Finset V → ℕ) (x : E → ℝ) : ℝ :=
  (∑ e, (l e : ℝ) * x e) + ∑ C ∈ U, (w C : ℝ) * max ((∑ e ∈ g.cut C, x e) - Q C) 0

def LinFeas (g : Graph V E) (T : Finset V) (U : Finset (Finset V))
    (Q : Finset V → ℕ) (q : Point V E) : Prop :=
  EJ.Feas g T (edge q) ∧ (∀ C ∈ U, 0 ≤ slack q C) ∧
  (∀ C ∈ U, mass (edge q) (g.cut C) - Q C ≤ slack q C)

def linCost (l : E → ℚ) (U : Finset (Finset V)) (w : Finset V → ℚ) (q : Point V E) :=
  cost l (edge q) + ∑ C ∈ U, w C * slack q C

noncomputable def realPoint (g : Graph V E) (Q : Finset V → ℕ) (x : E → ℝ) : E ⊕ Finset V → ℝ :=
  Sum.elim x (fun C => max ((∑ e ∈ g.cut C, x e) - Q C) 0)

variable {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
    {l : E → ℚ} {w : Finset V → ℚ} {Q : Finset V → ℕ} {x : E → ℝ} {u : ℝ}

omit [DecidableEq E] in
private theorem cut (S : Finset V) (hc : 1 ≤ ∑ e ∈ g.cut S, x e) :
    Safe (realPoint g Q x) u (fun q _ => 1 ≤ mass (edge q) (g.cut S)) := by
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
    Safe (realPoint g Q x) u (fun q _ => mass (edge q) (g.cut C) - Q C ≤ slack q C) := by
  classical
  refine Safe.row ⟨Sum.elim (fun e => if e ∈ g.cut C then -1 else 0)
    (fun S => if S = C then 1 else 0),0,Q C⟩ (fun q t => ?_) ?_
  · rw [eval,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,ite_mul,zero_mul,one_mul,neg_mul,
      neg_one_mul,Finset.sum_ite_eq',mem_univ,ite_true,← sum_filter,sum_neg_distrib,
      filter_mem_eq_inter,univ_inter,add_zero,zero_add]
    unfold mass edge slack
    constructor <;> intro h <;> linarith
  · rw [evalExt,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,realPoint,apply_ite Rat.cast,Rat.cast_zero,
      Rat.cast_one,Rat.cast_neg,Rat.cast_natCast,Rat.cast_ofNat,ite_mul,zero_mul,one_mul,neg_mul,
      neg_one_mul,Finset.sum_ite_eq',mem_univ,ite_true,← sum_filter,sum_neg_distrib,
      filter_mem_eq_inter,univ_inter,add_zero,zero_add]
    linarith only [le_max_left ((∑ e ∈ g.cut C, x e) - Q C) 0]

omit [DecidableEq E] in
theorem feasible_ext (h : RealFeas g T x) :
    Safe (realPoint g Q x) u (fun q _ => LinFeas g T U Q q) := by
  have he : Safe (realPoint g Q x) u (fun q _ => ∀ e, 0 ≤ edge q e) :=
    Safe.all fun e => Safe.coord_nn (y := realPoint g Q x) (.inl e) (h.1 e)
  have hc : Safe (realPoint g Q x) u (fun q _ =>
      ∀ S, oddCut T S → 1 ≤ mass (edge q) (g.cut S)) := by
    apply Safe.all
    intro S
    exact Safe.imp fun hS => cut S (h.2 S hS)
  have hs : Safe (realPoint g Q x) u (fun q _ => ∀ C ∈ U, 0 ≤ slack q C) := by
    apply Safe.all
    intro C
    exact Safe.imp fun _ => Safe.coord_nn (y := realPoint g Q x) (.inr C)
      (le_max_right ((∑ e ∈ g.cut C, x e) - Q C) 0)
  have hd : Safe (realPoint g Q x) u (fun q _ => ∀ C ∈ U,
      mass (edge q) (g.cut C) - Q C ≤ slack q C) := by
    apply Safe.all
    intro C
    exact Safe.imp fun _ => slack_row C
  exact ((he.conj hc).conj (hs.conj hd)).congr (fun _ _ => by rfl)

omit [DecidableEq E] in
theorem objective_ext (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (Q : Finset V → ℕ) (x : E → ℝ) :
    Safe (realPoint g Q x) (realEnergy g l U w Q x) (fun q t => linCost l U w q ≤ t) := by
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
theorem energy_le_lin (q : Point V E) (hq : LinFeas g T U Q q)
    (hw : ∀ C ∈ U, 0 ≤ w C) : energy g l U w (fun C => Q C) (edge q) ≤ linCost l U w q := by
  unfold energy linCost
  apply add_le_add_right
  apply sum_le_sum
  intro C hC
  exact mul_le_mul_of_nonneg_left (max_le (hq.2.2 C hC) (hq.2.1 C hC)) (hw C hC)

/-- Uniform real-coordinate version of the even-cap rounding theorem. 
The same finite forest is optimal among all real fractional joins. -/
theorem real_rounding (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → Q A ≤ Q C)
    (hp : ∀ C ∈ U, 0 < Q C) (hev : ∀ C ∈ U, Even (Q C))
    (hx : RealFeas g T x) :
    ∃ J, Join g T J ∧ Model.Minimal g T J ∧
      ∀ y, RealFeas g T y →
        (energy g l U w (fun C => Q C) (ind J) : ℝ) ≤ realEnergy g l U w Q y := by
  classical
  have cover : EJ.Covers g T (univ : Finset E) := by
    intro S h
    rw [univ_inter]
    by_contra hn
    have hh := hx.2 S h
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, sum_empty] at hh
    norm_num at hh
  obtain ⟨A,_,hA⟩ := EJ.prune cover
  obtain ⟨B,_,hB,hBmin⟩ := TwinStep.cycle_prune hA
  let P := (univ : Finset (Finset E)).filter fun J => Join g T J ∧ Model.Minimal g T J
  have hb : B ∈ P := mem_filter.mpr ⟨mem_univ _,hB,hBmin⟩
  let f := fun J : Finset E => energy g l U w (fun C => Q C) (ind J)
  obtain ⟨J,hJ,hmin⟩ := P.exists_min_image f ⟨B,hb⟩
  have hj := (mem_filter.mp hJ).2
  refine ⟨J,hj.1,hj.2,?_⟩
  intro y hy
  let q : Point V E := Sum.elim (ind J) (fun C => max (mass (ind J) (g.cut C) - Q C) 0)
  have hq : LinFeas g T U Q q := by
    have h := Interpolation.admissible_ind hj.1
    exact ⟨⟨fun e => (h.1 e).1,h.2⟩,fun C _ => le_max_right _ _,fun C _ => le_max_left _ _⟩
  have hsafe := (feasible_ext (Q := Q) (U := U) (x := y)
    (u := realEnergy g l U w Q y) hy).conj (objective_ext g l U w Q y)
  apply hsafe.transfer ⟨linCost l U w q,q,hq,le_rfl⟩
  rintro t ⟨p,hp',hpt⟩
  obtain ⟨n,K,D,_,_,hd,hm,hcost,_⟩ := rounding_even lam ht hf hl hw mono hp hev hp'.1
  have hD : D ∈ P := mem_filter.mpr ⟨mem_univ _,hd,hm⟩
  exact ((hmin D hD).trans hcost).trans ((energy_le_lin p hp' hw).trans hpt)

omit [Fintype V] [DecidableEq E] in
lemma realEnergy_cast (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (Q : Finset V → ℕ) (z : E → ℚ) :
    (energy g l U w (fun C => Q C) z : ℝ) =
      realEnergy g l U w Q (fun e => (z e : ℝ)) := by
  simp [energy,realEnergy,cost,mass,Rat.cast_max,Rat.cast_sum,Rat.cast_sub,Rat.cast_natCast]

/-- Equality with the real relaxation, attained by a minimal join.
The objective cannot be improved even by multiplicities. -/
theorem real_rounding_complete
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → Q A ≤ Q C)
    (hp : ∀ C ∈ U, 0 < Q C) (hev : ∀ C ∈ U, Even (Q C))
    (hx : RealFeas g T x) :
    ∃ J, Join g T J ∧ Model.Minimal g T J ∧
      RealFeas g T (fun e => (ind J e : ℝ)) ∧
      realEnergy g l U w Q (fun e => (ind J e : ℝ)) =
        (energy g l U w (fun C => Q C) (ind J) : ℝ) ∧
      (∀ y, RealFeas g T y →
        (energy g l U w (fun C => Q C) (ind J) : ℝ) ≤ realEnergy g l U w Q y) ∧
      (∀ n, DiscountedV6.MultiJoin g T n →
        energy g l U w (fun C => Q C) (ind J) ≤
          energy g l U w (fun C => Q C) (counts n)) := by
  obtain ⟨J,hj,hm,hreal⟩ := real_rounding lam ht hf hl hw mono hp hev hx
  refine ⟨J,hj,hm,DiscountedV6.realFeas_ind hj,(realEnergy_cast g l U w Q (ind J)).symm,hreal,?_⟩
  intro n hn
  obtain ⟨K,hk,_,hle,_⟩ := DiscountedV6.multiset_forest (U := U) hn hl hw
  have h₁ := hreal _ (DiscountedV6.realFeas_ind hk)
  rw [← realEnergy_cast] at h₁
  exact ((Rat.cast_le (K := ℝ)).mp h₁).trans (energy_mono hl hw hle)

end PCTSP.RealQuotaV6
