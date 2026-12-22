module

public import PCTSP.CompactRootFlowV7

@[expose] public section

/-!
Rational max-flow min-cut for labelled undirected graphs. We use a signed
flow per edge and the rational Fourier–Motzkin attainment theorem already
available in PCTSP. Residual reachability is expressed by feasible tangent
directions, avoiding a simple-path lemma. This is adapted conceptually from
the residual augmentation proof in CSLib Frontier
`Algorithms.Lean.MaxFlow.RealFlow` (Samuel Schlesinger, Apache-2.0), but
works with the existing Lean 4.19 and labelled-edge representation.
No runtime is claimed for this existence proof.
-/
namespace PCTSP.CompactRootFlowV7
open Finset Model Eliminate

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

private def inc (g : Graph V E) (v : V) (e : E) : ℚ :=
  (if g.b e = v then 1 else 0) - (if g.a e = v then 1 else 0)

private def rhs (r t v : V) : ℚ :=
  (if v = t then 1 else 0) - (if v = r then 1 else 0)

private def sbal (g : Graph V E) (z : E → ℚ) (v : V) : ℚ :=
  ∑ e, inc g v e * z e

private def signedBox (x z : E → ℚ) : Prop :=
  ∀ e, -x e ≤ z e ∧ z e ≤ x e

private def signedFeasible (g : Graph V E) (r t : V) (x : E → ℚ)
    (d : ℚ) (z : E → ℚ) : Prop :=
  signedBox x z ∧ ∀ v, sbal g z v = rhs r t v * d

private def toFlow (z : E → ℚ) (e : E) (b : Bool) : ℚ :=
  if b then max (-z e) 0 else max (z e) 0

omit [Fintype E] [DecidableEq E] in
private theorem toFlow_net (z : E → ℚ) (e : E) : net (toFlow z) e = z e := by
  by_cases h : 0 ≤ z e
  · simp [net,toFlow,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · have hh := le_of_not_ge h
    simp [net,toFlow,max_eq_left (neg_nonneg.mpr hh),max_eq_right hh]

omit [Fintype V] [DecidableEq E] in
private theorem balance_signed (g : Graph V E) (z : E → ℚ) (v : V) :
    balance g (toFlow z) v = sbal g z v := by
  unfold balance sbal
  apply sum_congr rfl
  intro e _
  rw [toFlow_net]
  unfold inc
  split_ifs <;> ring

omit [Fintype V] [DecidableEq E] in
private theorem single_of_signed {g : Graph V E} {r t : V} {x : E → ℚ}
    {d : ℚ} {z : E → ℚ} (h : signedFeasible g r t x d z) (hx : ∀ e, 0 ≤ x e) :
    SingleFlow g r t x d (toFlow z) := by
  refine ⟨?_,?_,?_⟩
  · intro e b; cases b <;> simp [toFlow]
  · intro e b; cases b
    · exact max_le (h.1 e).2 (hx e)
    · exact max_le (by linarith [(h.1 e).1]) (hx e)
  · intro v
    rw [balance_signed,h.2]
    unfold rhs
    split_ifs <;> ring

omit [Fintype V] [DecidableEq E] in
private theorem sbal_add (g : Graph V E) (z q : E → ℚ) (v : V) :
    sbal g (fun e => z e + q e) v = sbal g z v + sbal g q v := by
  simp [sbal,mul_add,sum_add_distrib]

omit [Fintype V] [DecidableEq E] in
private theorem sbal_mul (g : Graph V E) (z : E → ℚ) (a : ℚ) (v : V) :
    sbal g (fun e => a * z e) v = a * sbal g z v := by
  rw [sbal,sbal,mul_sum]
  exact sum_congr rfl fun e _ => by ring

/-- Rational maximum signed flow exists by FM elimination. -/
private theorem max_signed (g : Graph V E) (r t : V) (x : E → ℚ)
    (hx : ∀ e, 0 ≤ x e) (htr : t ≠ r) :
    ∃ d z, signedFeasible g r t x d z ∧
      ∀ d' z', signedFeasible g r t x d' z' → d' ≤ d := by
  have hlo : Poly (fun (z : E → ℚ) (_ : ℚ) => ∀ e, -x e ≤ z e) := by
    apply Poly.all
    intro e
    refine Poly.row ⟨fun i => if i = e then 1 else 0,0,x e⟩ (fun z u => ?_)
    simp [eval,ite_mul]
    constructor <;> intro hh <;> linarith
  have hhi : Poly (fun (z : E → ℚ) (_ : ℚ) => ∀ e, z e ≤ x e) := by
    apply Poly.all
    intro e
    refine Poly.row ⟨fun i => if i = e then -1 else 0,0,x e⟩ (fun z u => ?_)
    simp [eval,ite_mul]
  have hbal : Poly (fun (z : E → ℚ) (u : ℚ) => ∀ v, sbal g z v = rhs r t v * (-u)) := by
    apply Poly.all
    intro v
    have h1 : Poly (fun (z : E → ℚ) (u : ℚ) => 0 ≤ sbal g z v + rhs r t v * u) := by
      exact Poly.row ⟨inc g v,rhs r t v,0⟩ (fun z u => by simp [eval,sbal,add_comm])
    have h2 : Poly (fun (z : E → ℚ) (u : ℚ) => 0 ≤ -(sbal g z v + rhs r t v * u)) := by
      refine Poly.row ⟨fun e => -inc g v e,-rhs r t v,0⟩ (fun z u => ?_)
      simp [eval,sbal,neg_mul,sum_neg_distrib]
      constructor <;> intro hh <;> linarith
    apply (h1.conj h2).congr
    intro z u; rw [mul_neg]
    constructor <;> intro hh
    · linarith [hh.1,hh.2]
    · constructor <;> linarith
  have hpoly : Poly (fun (z : E → ℚ) (u : ℚ) => signedFeasible g r t x (-u) z) := by
    apply (hlo.conj (hhi.conj hbal)).congr
    intro z u
    constructor
    · rintro ⟨hl,hu,hb⟩
      exact ⟨fun e => ⟨hl e,hu e⟩,hb⟩
    · intro h
      exact ⟨fun e => (h.1 e).1,fun e => (h.1 e).2,h.2⟩
  have hzero : signedFeasible g r t x (-0) (fun _ => 0) := by
    refine ⟨fun e => ⟨neg_nonpos.mpr (hx e),hx e⟩,fun v => by simp [sbal]⟩
  have hbound : ∃ w, ∀ u, (∃ z, signedFeasible g r t x (-u) z) → w ≤ u := by
    refine ⟨-mass x (g.cut {t}),?_⟩
    rintro u ⟨z,hz⟩
    have hh := cut_of_flow (single_of_signed hz hx) {t} (by simpa using Ne.symm htr) (by simp)
    linarith
  obtain ⟨u,⟨z,hz⟩,hm⟩ := hpoly.min ⟨0,fun _ => 0,hzero⟩ hbound
  refine ⟨-u,z,hz,fun d' z' h' => ?_⟩
  have hh : signedFeasible g r t x (-(-d')) z' := by simpa using h'
  linarith [hm (-d') ⟨z',hh⟩]

/-- At the active upper and lower bounds, the direction points inward. -/
private def inCone (x z q : E → ℚ) : Prop :=
  ∀ e, (z e = x e → q e ≤ 0) ∧ (z e = -x e → 0 ≤ q e)

omit [Fintype E] [DecidableEq E] in
private theorem cone_add {x z p q : E → ℚ} (hp : inCone x z p) (hq : inCone x z q) :
    inCone x z (fun e => p e + q e) := by
  intro e; exact ⟨fun h => add_nonpos ((hp e).1 h) ((hq e).1 h),
    fun h => add_nonneg ((hp e).2 h) ((hq e).2 h)⟩

omit [DecidableEq E] in
private theorem cone_step {x z q : E → ℚ} (hb : signedBox x z) (hq : inCone x z q) :
    ∃ μ : ℚ, 0 < μ ∧ signedBox x (fun e => z e + μ * q e) := by
  classical
  let rad (e : E) : ℚ :=
    if 0 < q e then (x e - z e) / q e
    else if q e < 0 then (z e + x e) / (-q e) else 1
  have hr (e : E) : 0 < rad e := by
    unfold rad
    split_ifs with hp hn
    · apply div_pos _ hp
      have hneq : z e ≠ x e := fun h => (not_le_of_gt hp) ((hq e).1 h)
      linarith [(hb e).2,lt_of_le_of_ne (hb e).2 hneq]
    · refine div_pos ?_ (by linarith)
      have hneq : -x e ≠ z e := fun h => (not_le_of_gt hn) ((hq e).2 h.symm)
      linarith [lt_of_le_of_ne (hb e).1 hneq]
    · norm_num
  let A := insert (1:ℚ) (univ.image rad)
  obtain ⟨μ,hμ,hmin⟩ := A.exists_min_image id ⟨1,by simp [A]⟩
  have hpos : 0 < μ := by
    rcases mem_insert.mp hμ with he|he
    · rw [he]; norm_num
    · obtain ⟨e,_,he⟩ := mem_image.mp he
      rw [← he]; exact hr e
  refine ⟨μ,hpos,fun e => ?_⟩
  change -x e ≤ z e + μ * q e ∧ z e + μ * q e ≤ x e
  have hle : μ ≤ rad e := hmin _ (mem_insert_of_mem (mem_image.mpr ⟨e,mem_univ _,rfl⟩))
  by_cases hp : 0 < q e
  · simp [rad,hp] at hle
    have hh := (le_div_iff₀ hp).mp hle
    constructor
    · linarith [(hb e).1,mul_nonneg hpos.le hp.le]
    · linarith
  · by_cases hn : q e < 0
    · simp [rad,hp,hn] at hle
      have hneg : 0 < -q e := by linarith
      have hh := (le_div_iff₀ hneg).mp hle
      rw [mul_neg] at hh
      constructor
      · linarith
      · linarith [(hb e).2,mul_nonpos_of_nonneg_of_nonpos hpos.le hn.le]
    · have hq0 : q e = 0 := by linarith
      simp [hq0,hb e]

/-- Reachability from r by a feasible tangent direction carrying a unit of
signed flow. No path representation is necessary. -/
private def reachable (g : Graph V E) (r : V) (x z : E → ℚ) (v : V) : Prop :=
  ∃ q, inCone x z q ∧ ∀ w, sbal g q w = rhs r v w

omit [Fintype V] [DecidableEq E] in
private theorem reach_root (g : Graph V E) (r : V) (x z : E → ℚ) :
    reachable g r x z r := by
  refine ⟨fun _ => 0,fun e => ⟨fun _ => le_rfl,fun _ => le_rfl⟩,?_⟩
  intro v; simp [sbal,rhs]

omit [Fintype V] in
private theorem reach_forward {g : Graph V E} {r : V} {x z : E → ℚ}
    (e : E) (ha : reachable g r x z (g.a e)) (h : z e < x e) :
    reachable g r x z (g.b e) := by
  obtain ⟨q,hq,hb⟩ := ha
  let p : E → ℚ := fun i => if i = e then 1 else 0
  have hc : inCone x z p := by
    intro i
    by_cases hi : i = e
    · subst i; exact ⟨fun hh => False.elim ((ne_of_lt h) hh),fun _ => by simp [p]⟩
    · simp [p,hi]
  refine ⟨fun i => q i + p i,cone_add hq hc,fun v => ?_⟩
  rw [sbal_add,hb]
  have hbal : sbal g p v = rhs (g.a e) (g.b e) v := by
    simp [sbal,p,mul_ite,inc,rhs,eq_comm]
  rw [hbal]
  unfold rhs; ring

omit [Fintype V] in
private theorem reach_backward {g : Graph V E} {r : V} {x z : E → ℚ}
    (e : E) (hb : reachable g r x z (g.b e)) (h : -x e < z e) :
    reachable g r x z (g.a e) := by
  obtain ⟨q,hq,hb⟩ := hb
  let p : E → ℚ := fun i => if i = e then -1 else 0
  have hc : inCone x z p := by
    intro i
    by_cases hi : i = e
    · subst i; exact ⟨fun _ => by simp [p],fun hh => False.elim ((ne_of_gt h) hh)⟩
    · simp [p,hi]
  refine ⟨fun i => q i + p i,cone_add hq hc,fun v => ?_⟩
  rw [sbal_add,hb]
  have hbal : sbal g p v = rhs (g.b e) (g.a e) v := by
    simp only [sbal,p,mul_ite,mul_neg,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    unfold inc rhs
    simp only [eq_comm]
    ring
  rw [hbal]
  unfold rhs; ring

omit [Fintype V] [DecidableEq E] in
private theorem reach_not_sink {g : Graph V E} {r t : V} {x z : E → ℚ} {d : ℚ}
    (h : signedFeasible g r t x d z)
    (hm : ∀ d' z', signedFeasible g r t x d' z' → d' ≤ d) :
    ¬ reachable g r x z t := by
  rintro ⟨q,hq,hb⟩
  obtain ⟨μ,hpos,hbox⟩ := cone_step h.1 hq
  have h' : signedFeasible g r t x (d+μ) (fun e => z e + μ * q e) := by
    refine ⟨hbox,fun v => ?_⟩
    rw [sbal_add,sbal_mul,h.2,hb]
    ring
  linarith [hm _ _ h']

/-- Rational max-flow min-cut: the exposed feasibility premise is
unconditionally proved in the existing labelled-edge representation. -/
theorem rationalFlowExists_proved (g : Graph V E) (r : V) :
    RationalFlowExists g r := by
  classical
  intro t x d htr hx hd hcut
  obtain ⟨D,z,hz,hm⟩ := max_signed g r t x hx htr
  let S := univ.filter (fun v => ¬ reachable g r x z v)
  have hrs : r ∉ S := by simp [S,reach_root]
  have hts : t ∈ S := by simpa [S] using reach_not_sink hz hm
  have hD : D = mass x (g.cut S) := by
    have hf := single_of_signed hz hx
    have hsum : (∑ v ∈ S, balance g (toFlow z) v) = D := by
      simp only [hf.cons,sum_sub_distrib,sum_ite_eq',hts,hrs,ite_true,ite_false,sub_zero]
    rw [sum_balance] at hsum
    rw [← hsum,mass,Graph.cut,sum_filter]
    apply sum_congr rfl
    intro e _
    rw [toFlow_net]
    by_cases ha : g.a e ∈ S <;> by_cases hb : g.b e ∈ S
    · simp [ha,hb]
    · have har : ¬ reachable g r x z (g.a e) := (mem_filter.mp ha).2
      have hbr : reachable g r x z (g.b e) := by simpa [S] using hb
      have hne : ¬ -x e < z e := fun h => har (reach_backward e hbr h)
      have he : z e = -x e := le_antisymm (le_of_not_gt hne) (hz.1 e).1
      simp [ha,hb,he]
    · have har : reachable g r x z (g.a e) := by simpa [S] using ha
      have hbr : ¬ reachable g r x z (g.b e) := (mem_filter.mp hb).2
      have hne : ¬ z e < x e := fun h => hbr (reach_forward e har h)
      have he : z e = x e := le_antisymm (hz.1 e).2 (le_of_not_gt hne)
      simp [ha,hb,he]
    · simp [ha,hb]
  have hle := hcut S hrs hts
  rw [← hD] at hle
  by_cases hD0 : D = 0
  · have hd0 : d = 0 := by linarith
    subst d
    refine ⟨fun _ _ => 0,⟨fun _ _ => le_rfl,fun e _ => hx e,?_⟩⟩
    intro v; simp [balance,net]
  · have hDpos : 0 < D := lt_of_le_of_ne (hd.trans hle) (Ne.symm hD0)
    let a := d / D
    have ha0 : 0 ≤ a := div_nonneg hd hDpos.le
    have ha1 : a ≤ 1 := (div_le_iff₀ hDpos).mpr (by linarith)
    have h' : signedFeasible g r t x d (fun e => a * z e) := by
      refine ⟨fun e => ?_,fun v => ?_⟩
      · change -x e ≤ a * z e ∧ a * z e ≤ x e
        constructor
        · nlinarith [mul_le_mul_of_nonneg_left (hz.1 e).1 ha0,
            mul_le_mul_of_nonneg_right ha1 (hx e)]
        · nlinarith [mul_le_mul_of_nonneg_left (hz.1 e).2 ha0,
            mul_le_mul_of_nonneg_right ha1 (hx e)]
      · rw [sbal_mul,hz.2]
        have he : a * D = d := by
          exact div_mul_cancel₀ _ hD0
        rw [← he]
        ring
    exact ⟨_,single_of_signed h' hx⟩

/-- Both directions of the compact flow projection are now unconditional. -/
theorem flow_equiv_proved {g : Graph V E} {r : V} {x : E → ℚ}
    {y : V → ℚ} :
    (∃ f, FeasibleFlow g r x y f) ↔ Model.Feasible g r x y :=
  flow_equiv (rationalFlowExists_proved g r)
/-- A rational optimizer of the compact matrix problem is optimal also
against real feasible rooted cut-LP competitors. No max-flow or
integrality premise remains. -/
theorem optimal_transfer_real_proved {g : Graph V E} {r : V} {c : E → ℚ}
    {π : V → ℚ} {x : E → ℚ} {y : V → ℚ} {f : V → E → Bool → ℚ}
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (h : FeasibleFlow g r x y f)
    (hmin : ∀ x' y' f', FeasibleFlow g r x' y' f' →
      lp c π y x ≤ lp c π y' x') :
    Model.Feasible g r x y ∧
      ∀ x' y', Model.RealFeasible g r x' y' →
        (lp c π y x : ℝ) ≤ realLP c π y' x' :=
  optimal_transfer_real hc hp (rationalFlowExists_proved g r) h hmin

end PCTSP.CompactRootFlowV7
