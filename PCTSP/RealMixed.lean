module

public import PCTSP.Strict
public import PCTSP.RealLP

@[expose] public section

/-! Transfer uniform mixed-prize bounds to the real cut relaxation. -/
namespace PCTSP.Eliminate.Safe
open Finset
variable {I J : Type} [Fintype I] [Fintype J] {y : I → ℝ} {w : J → ℝ} {u : ℝ}
    {P : (I → ℚ) → ℚ → Prop}

private def pad (r : Row I) : Row (I ⊕ J) :=
  ⟨Sum.elim r.a (fun _ => 0),r.b,r.c⟩

/-- Adjoin a block of variables not used by the old rows. -/
theorem extend (h : Safe y u P) (w : J → ℝ) :
    Safe (Sum.elim y w) u (fun z t => P (fun i => z (.inl i)) t) := by
  classical
  obtain ⟨A,ha,hf⟩ := h
  refine ⟨A.image pad,fun z t => ?_,?_⟩
  · simp [ha,Fits,eval,pad,Fintype.sum_sum_type]
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    simpa [evalExt,pad,Fintype.sum_sum_type] using hf s hs

theorem coord_le (i j : I) (h : y i ≤ y j) :
    Safe y u (fun z _ => z i ≤ z j) := by
  classical
  refine row ⟨fun k => (if k = j then 1 else 0) - (if k = i then 1 else 0),0,0⟩
    (fun z t => ?_) ?_
  · simp [eval,sub_mul,sum_sub_distrib,ite_mul]
  · simpa [evalExt,Rat.cast_sub,apply_ite Rat.cast,sub_mul,sum_sub_distrib,ite_mul] using h

theorem coord_nn (i : I) (h : 0 ≤ y i) : Safe y u (fun z _ => 0 ≤ z i) := by
  classical
  refine row ⟨fun k => if k = i then 1 else 0,0,0⟩ (fun z t => ?_) ?_
  · simp [eval,ite_mul]
  · simpa [evalExt,apply_ite Rat.cast,ite_mul] using h

/-- A rational feasible point no more costly than the specified real one. -/
theorem rationalize (h : Safe y u P) (hf : ∃ t z, P z t)
    (hb : ∀ t, (∃ z, P z t) → 0 ≤ t) :
    ∃ t z, P z t ∧ (t : ℝ) ≤ u := by
  have hp : Poly P := by
    obtain ⟨A,ha,_⟩ := h
    exact ⟨A,ha⟩
  obtain ⟨t,⟨z,hz⟩,ht⟩ := hp.min hf ⟨0,hb⟩
  exact ⟨t,z,hz,h.transfer hf ht⟩

end PCTSP.Eliminate.Safe

namespace PCTSP.Edges
open Finset Model Eliminate
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {g : Graph V E} {r : V} {c p : E → ℚ} {π : V → ℚ}
    {x q : E → ℝ} {y : V → ℝ}

structure RealMixedLP (g : Graph V E) (r : V) (x : E → ℝ) (y : V → ℝ) (q : E → ℝ) : Prop
    extends RealFeasible g r x y where
  q0 : ∀ e, 0 ≤ q e
  qx : ∀ e, q e ≤ x e
  qa : ∀ e, q e ≤ y (g.a e)
  qb : ∀ e, q e ≤ y (g.b e)

noncomputable def realMixedValue (c p : E → ℚ) (π : V → ℚ)
    (x : E → ℝ) (y : V → ℝ) (q : E → ℝ) : ℝ :=
  (∑ e, (c e : ℝ) * x e) + (∑ e, (1 - q e) * (p e : ℝ)) + ∑ v, (1 - y v) * (π v : ℝ)

namespace RealMixedLP
abbrev Point (V E : Type) := (E ⊕ V) ⊕ E → ℚ
def X (z : Point V E) (e : E) := z (.inl (.inl e))
def Y (z : Point V E) (v : V) := z (.inl (.inr v))
def Q (z : Point V E) (e : E) := z (.inr e)
def pack {R : Type} (x : E → R) (y : V → R) (q : E → R) : (E ⊕ V) ⊕ E → R :=
  Sum.elim (Sum.elim x y) q

theorem system (h : RealMixedLP g r x y q) (u : ℝ) :
    Safe (pack x y q) u (fun z _ => MixedLP g r (X z) (Y z) (Q z)) := by
  have hf : Safe (pack x y q) u (fun z _ => Feasible g r (X z) (Y z)) :=
    (LP.feasible_ext h.toRealFeasible).extend q
  have h0 : Safe (pack x y q) u (fun z _ => ∀ e, 0 ≤ Q z e) :=
    Safe.all fun e => Safe.coord_nn (y := pack x y q) (.inr e) (h.q0 e)
  have hx : Safe (pack x y q) u (fun z _ => ∀ e, Q z e ≤ X z e) :=
    Safe.all fun e => Safe.coord_le (y := pack x y q) (.inr e) (.inl (.inl e)) (h.qx e)
  have ha : Safe (pack x y q) u (fun z _ => ∀ e, Q z e ≤ Y z (g.a e)) :=
    Safe.all fun e => Safe.coord_le (y := pack x y q) (.inr e) (.inl (.inr (g.a e))) (h.qa e)
  have hb : Safe (pack x y q) u (fun z _ => ∀ e, Q z e ≤ Y z (g.b e)) :=
    Safe.all fun e => Safe.coord_le (y := pack x y q) (.inr e) (.inl (.inr (g.b e))) (h.qb e)
  apply (hf.conj (h0.conj (hx.conj (ha.conj hb)))).congr
  intro z t
  constructor
  · rintro ⟨p,h0,hx,ha,hb⟩
    exact ⟨p.hx,p.hy0,p.hy1,p.hyr,p.hcut,h0,hx,ha,hb⟩
  · intro p
    exact ⟨⟨p.x0,p.y0,p.y1,p.root,p.cover⟩,p.q0,p.qx,p.qa,p.qb⟩

private theorem expand {I R : Type} [Fintype I] [CommRing R] (a b : I → R) :
    ∑ i, (1 - a i) * b i = (∑ i, b i) - ∑ i, b i * a i := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

omit [DecidableEq V] in
theorem objective (c p : E → ℚ) (π : V → ℚ) (x : E → ℝ) (y : V → ℝ) (q : E → ℝ) :
    Safe (pack x y q) (realMixedValue c p π x y q)
      (fun z t => mixedValue c p π (X z) (Y z) (Q z) ≤ t) := by
  refine Safe.row ⟨Sum.elim (Sum.elim (fun e => -c e) π) p,1,
    -(∑ e, p e) - ∑ v, π v⟩ (fun z t => ?_) ?_
  · rw [eval,Fintype.sum_sum_type,Fintype.sum_sum_type,mixedValue,expand,expand]
    simp only [Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib,one_mul,X,Y,Q,cost]
    constructor <;> intro k <;> linarith
  · rw [evalExt,Fintype.sum_sum_type,Fintype.sum_sum_type,realMixedValue,expand,expand]
    simp only [pack,Sum.elim_inl,Sum.elim_inr,Rat.cast_sub,Rat.cast_neg,Rat.cast_one,Rat.cast_sum,
      neg_mul,sum_neg_distrib,one_mul]
    linarith

end RealMixedLP

def RealUniformMixed (α : ℚ) : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Graph A B) (o : A) (c p : B → ℚ) (π : A → ℚ),
    (∀ e, 0 ≤ c e) → (∀ e, 0 ≤ p e) → (∀ v, 0 ≤ π v) →
    ∃ W w, Walk G o o W w ∧ ∀ x y q, RealMixedLP G o x y q →
      (mixedIntegral c p π W w : ℝ) ≤ (α : ℝ) * realMixedValue c p π x y q

theorem UniformMixed.real {α : ℚ} (h : UniformMixed α) (ha : 0 ≤ α) : RealUniformMixed α := by
  intro V E _ _ _ _ g r c p π hc hp hv
  obtain ⟨W,w,ht,hu⟩ := h V E g r c p π hc hp hv
  refine ⟨W,w,ht.euler,?_⟩
  intro x y q hf
  have hs := (hf.system _).conj (RealMixedLP.objective c p π x y q)
  obtain ⟨t,z,⟨hz,hzt⟩,htu⟩ := hs.rationalize
    ⟨mixedValue c p π (counts w) (ind W) (hits w),
      RealMixedLP.pack (counts w) (ind W) (hits w),integral_feasible ht,le_rfl⟩
    (fun _ ⟨_,hfe,hb⟩ => (mixed_nonneg hc hp hv hfe).trans hb)
  have hbound := (hu _ _ _ hz).trans (mul_le_mul_of_nonneg_left hzt ha)
  exact (by exact_mod_cast hbound :
    (mixedIntegral c p π W w : ℝ) ≤ (α : ℝ) * t).trans
      (mul_le_mul_of_nonneg_left htu (by exact_mod_cast ha))

theorem real_mixed_gap : RealUniformMixed (3/2) :=
  uniform_mixed_gap.real (by norm_num)

end PCTSP.Edges
