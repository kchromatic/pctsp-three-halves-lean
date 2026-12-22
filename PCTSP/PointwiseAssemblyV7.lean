module

public import PCTSP.MainAlgorithmV6
public import PCTSP.TwoBudgets
public import PCTSP.ExecutableSupplementV7

@[expose] public section

/-! Pointwise assembly of the v6 proof.
A rooted LP point is selected first, a first-growth supplement is computed,
and its augmented half-vector is rounded. Only the resulting pointwise
energy inequality is needed, not a globally optimal discounted join. -/
namespace PCTSP.Model.PointwiseV7
open Finset Interpolation DiscountedV6
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {r : V} {c x : E → ℚ} {π β y : V → ℚ}

structure Assembly (g : Graph V E) (r : V) (c : E → ℚ) (π β : V → ℚ) where
  K : Finset V
  T : Finset V
  B : Finset E
  tree : First.Trace g r c β K T B
  grow : Second.Growth g K c π
  J : Finset E
  W : Finset V
  F : Finset E
  head : E → V
  scan : Second.Scanned grow (ind J) (marks g K J) W F head
  rooted : Scan.Rooted g W (marks g K J) F
  join : Join g T J
  minimal : Minimal g T J

namespace Assembly
variable (a : Assembly g r c π β)
def output := mult a.B a.J a.F
include a

theorem tour : Tour g r a.W a.output := by
  have kw := Subset.trans a.scan.base a.scan.marks
  refine ⟨kw a.tree.root,?_,?_,?_⟩
  · intro e he
    by_cases hb : e ∈ a.B
    · exact ⟨kw (a.tree.support e hb).1,kw (a.tree.support e hb).2⟩
    by_cases hj : e ∈ a.J
    · exact a.scan.toData.joinEndpoints e (by simp [ind,hj])
    by_cases hf : e ∈ a.F
    · exact a.rooted.supp e hf
    simp [output,mult,hb,hj,hf] at he
  · intro S hr v hv hw
    rw [output,mult_sum]
    by_cases hk : Disjoint S a.K
    · by_cases hm : Disjoint S (marks g a.K a.J)
      · obtain ⟨e,h1,h2⟩ := a.rooted.cut S hm v hw hv
        have h := card_pos.mpr (show (a.F ∩ g.cut S).Nonempty from ⟨e,mem_inter.mpr ⟨h1,h2⟩⟩)
        omega
      obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hm
      have hh := (mem_union.mp hi').resolve_left (disjoint_left.mp hk hi)
      have hd : (a.J ∩ g.cut S).Nonempty := by
        rcases mem_union.mp hh with h|h
        · obtain ⟨e,he,rfl⟩ := mem_image.mp h
          exact a.minimal.reaches a.join S (hk.mono_right a.tree.terminals) he (.inl hi)
        · obtain ⟨e,he,rfl⟩ := mem_image.mp h
          exact a.minimal.reaches a.join S (hk.mono_right a.tree.terminals) he (.inr hi)
      have := card_pos.mpr hd
      omega
    · obtain ⟨i,hi,hk'⟩ := not_disjoint_iff.mp hk
      let f := a.tree.rescan {r} (singleton_subset_iff.mpr a.tree.root) (mem_singleton_self _)
      obtain ⟨w,hw',p⟩ := f.reach i hk'
      obtain rfl := mem_singleton.mp hw'
      obtain ⟨e,he,hc⟩ := path_cut p S hi hr
      have := card_pos.mpr (show (a.B ∩ g.cut S).Nonempty from ⟨e,mem_inter.mpr ⟨f.sub he,hc⟩⟩)
      omega
  · intro S
    rw [output,mult_sum,Nat.even_iff]
    have h := a.tree.parity S
    have h' := a.join S
    omega

theorem walk : Walk g r r a.W a.output := a.tour.euler

/-- Joint estimate for arbitrary first-run budgets. -/
theorem bound (p : Feasible g r x y) (u : E → ℚ)
    (hu : ∀ e, 0 ≤ u e)
    (h₁ : (∑ e ∈ a.B, c e) + cost c u ≤ cost c x +
      ∑ v, if v ∈ a.K then 4 * (1 - y v) * β v else -(2 * y v * β v))
    (henergy : score g (fun e => c e - Second.load g a.grow.active a.grow.dur e)
      a.grow.active a.grow.dur a.J ≤
      energy g (fun e => c e - Second.load g a.grow.active a.grow.dur e)
        a.grow.active a.grow.dur (fun e => x e / 2 + u e)) :
    value c π a.W a.output ≤ 3/2 * cost c x + ∑ v,
      if v ∈ a.K then 4 * (1 - y v) * β v
      else (1 - y v / 4) * π v - 2 * y v * β v := by
  let z := fun e => x e / 2 + u e
  have hm : a.scan.toData.obj (ind a.J) ≤ a.scan.toData.obj z := henergy
  have hj (S : Finset V) (hs : S ∈ a.grow.active) :
      mass (Model.ind a.J) (g.cut S) = 0 ∨ 2 ≤ mass (Model.ind a.J) (g.cut S) := by
    have hd : Disjoint a.T S := (a.grow.outside S (mem_filter.mp hs).1 (mem_filter.mp hs).2).symm.mono_left a.tree.terminals
    have hp := a.join S
    rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at hp
    rw [mass_ind]
    by_cases h : (a.J ∩ g.cut S).card = 0
    · simp [h]
    · right
      exact_mod_cast (show 2 ≤ (a.J ∩ g.cut S).card by omega)
  have h₂ := GrowthV6.parity_bound a.scan a.rooted p.hy1 (z := z) (by
    intro S hS v hv
    have hc' := p.hcut S (fun hr => disjoint_left.mp hS hr a.tree.root) v hv
    have hpos : 0 ≤ mass u (g.cut S) := sum_nonneg fun e _ => hu e
    unfold z mass at *
    rw [sum_add_distrib,← Finset.sum_div]
    linarith only [hc',hpos]) hj hm
  have hsum : (∑ v, if v ∈ a.K then 4 * (1 - y v) * β v else -(2 * y v * β v)) +
      (∑ v, if v ∈ a.K then 0 else (1 - y v / 4) * π v) =
      ∑ v, if v ∈ a.K then 4 * (1 - y v) * β v
        else (1 - y v / 4) * π v - 2 * y v * β v := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _; split <;> ring
  unfold value output
  rw [mult_cost,← hsum]
  have hz' : cost c z = cost c x / 2 + cost c u := by
    simp [z,cost,mul_add,← mul_div_assoc,sum_add_distrib,Finset.sum_div]
  linarith only [h₁,h₂,hz']


omit a in
/-- Specialized budget bound for this particular LP point. -/
theorem three_halves (a : Assembly g r c π (fun v => 3 * π v / 8))
    (hp : ∀ v, 0 ≤ π v) (p : Feasible g r x y) (u : E → ℚ)
    (hu : ∀ e, 0 ≤ u e)
    (h₁ : (∑ e ∈ a.B, c e) + cost c u ≤ cost c x +
      ∑ v, if v ∈ a.K then 4 * (1 - y v) * (3 * π v / 8) else -(2 * y v * (3 * π v / 8)))
    (henergy : score g (fun e => c e - Second.load g a.grow.active a.grow.dur e)
      a.grow.active a.grow.dur a.J ≤
      energy g (fun e => c e - Second.load g a.grow.active a.grow.dur e)
        a.grow.active a.grow.dur (fun e => x e / 2 + u e)) :
    Walk g r r a.W a.output ∧ value c π a.W a.output ≤ 3/2 * lp c π y x := by
  refine ⟨a.walk,(a.bound p u hu h₁ henergy).trans ?_⟩
  rw [lp,mul_add,mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro v _
  have h := mul_nonneg (sub_nonneg.mpr (p.hy1 v)) (hp v)
  split <;> linarith only [h]

end Assembly

/-- Feasibility of the supplied supplement's augmented half-vector.
The original rooted cut constraints only cover the shore avoiding r;
parity of the first tree handles the complementary shore. -/
theorem supplement_feasible {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c β K T B) (p : Feasible g r x y) (u : E → ℚ)
    (hu : ∀ e, 0 ≤ u e)
    (ho : ∀ S : Finset V, r ∉ S → oddCut T S →
      1 ≤ mass (fun e => x e / 2 + u e) (g.cut S)) :
    EJ.Feas g T (fun e => x e / 2 + u e) := by
  refine ⟨fun e => add_nonneg (div_nonneg (p.hx e) (by norm_num)) (hu e), ?_⟩
  intro S h
  by_cases hr : r ∈ S
  · have h' := both_shores (Join.even (show Join g T B from tree.parity)) h
    simpa only [compl_cut] using ho Sᶜ (by simp [hr]) h'
  · exact ho S hr h

private theorem pricing_data {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4)) :
    let a := d.second
    let U := a.active
    let l := fun e => c e - Second.load g U a.dur e
    (∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C) ∧
      (∀ S ∈ U, Disjoint T S) ∧ Contraction.FreeInterior g U l ∧
      (∀ e, 0 ≤ l e) ∧ (∀ S ∈ U, 0 ≤ a.dur S) := by
  let a := d.second
  let U := a.active
  let l := fun e => c e - Second.load g U a.dur e
  have hn : ∀ e, 0 ≤ l e := by
    intro e
    unfold l U
    rw [a.load_active]
    exact sub_nonneg.mpr (a.feasible e)
  have ht : ∀ e ∈ d.f.D, l e = 0 := by
    intro e he
    unfold l U
    rw [a.load_active,a.tight e he,sub_self]
  have hu : U ⊆ d.f.fam := filter_subset _ _
  have hpos : ∀ S ∈ U, 0 < a.dur S := fun _ h => (mem_filter.mp h).2
  have hq : ∀ S ∈ U, Disjoint S K := fun S h => a.outside S (hu h) (hpos S h)
  have hlam := fun (A : Finset V) (ha : A ∈ U) (C : Finset V) (hC : C ∈ U) =>
    d.f.laminar A (hu ha) C (hu hC)
  exact ⟨hlam,fun S h => ((hq S h).mono_right tree.terminals).symm,
    d.f.free hu hq ht,hn,fun S h => (hpos S h).le⟩


/-- Assemble the actual supplied join and actual second scan. -/
theorem assemble {K T : Finset V} {B J : Finset E}
    (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4))
    (hj : Join g T J) (hm : Minimal g T J) :
    ∃ a : Assembly g r c π β,
      a.K = K ∧ a.T = T ∧ a.B = B ∧ a.J = J ∧ a.grow.active = d.second.active ∧ a.grow.dur = d.second.dur := by
  have hs : ∀ e, ind J e ≠ 0 → g.a e ∈ marks g K J ∧ g.b e ∈ marks g K J := by
    intro e he
    have h : e ∈ J := by by_contra hnot; simp [ind,hnot] at he
    exact ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h)),
      mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h))⟩
  obtain ⟨W,F,head,sc,root⟩ := d.scan_v6 (ind J) (marks g K J) subset_union_left hs
  exact ⟨⟨K,T,B,tree,d.second,J,W,F,head,sc,root,hj,hm⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 800000 in
/-- Start from a supplied LP point and a supplied valid supplement.
Every rounding direction is chosen by the supplied deterministic rule.
No discounted-join epigraph or optimum is needed. The returned walk uses
exactly the join returned by the existing executable rounding loop. -/
theorem bound_from_tree_with_solver {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4))
    (p : Feasible g r x y)
    (u : E → ℚ) (hu : ∀ e, 0 ≤ u e)
    (ho : ∀ S : Finset V, r ∉ S → oddCut T S →
      1 ≤ mass (fun e => x e / 2 + u e) (g.cut S))
    (h₁ : (∑ e ∈ B, c e) + cost c u ≤ cost c x +
      ∑ v, if v ∈ K then 4 * (1 - y v) * β v else -(2 * y v * β v)) :
    let b := d.second
    let U := b.active
    let l := fun e => c e - Second.load g U b.dur e
    ∀ pick, ExecutableLoopV6.DirectionRule g T l U b.dur pick →
      ∃ (a : Assembly g r c π β) (n : ℕ),
      a.B = B ∧ a.K = K ∧ a.T = T ∧
      ExecutableLoopV6.solve g U pick (fun e => x e / 2 + u e) = some (n,a.J) ∧
      ExactExecution g T l U b.dur (TwinStep.clip (fun e => x e / 2 + u e)) n a.J ∧
      n ≤ U.card + 1 ∧ Walk g r r a.W a.output ∧ value c π a.W a.output ≤ 3/2 * cost c x + ∑ v,
        if v ∈ a.K then 4 * (1-y v) * β v else (1-y v / 4) * π v - 2 * y v * β v := by
  intro b U l pick rule
  obtain ⟨_,ht,_,hl,hw⟩ := pricing_data tree d
  have hz := supplement_feasible tree p u hu ho
  obtain ⟨n,J,he,hex,hj,hm,hcost,hn⟩ := ExecutableLoopV6.solve_spec rule ht hl hw hz
  obtain ⟨a,haK,haT,haB,haJ,haactive,hadur⟩ := assemble tree d hj hm
  have hcost' : score g (fun e => c e - Second.load g a.grow.active a.grow.dur e)
      a.grow.active a.grow.dur a.J ≤
      energy g (fun e => c e - Second.load g a.grow.active a.grow.dur e)
        a.grow.active a.grow.dur (fun e => x e / 2 + u e) := by
    rw [haactive,hadur,haJ]
    exact hcost
  have h₁' : (∑ e ∈ a.B, c e) + cost c u ≤ cost c x +
      ∑ v, if v ∈ a.K then 4 * (1 - y v) * β v else -(2 * y v * β v) := by
    simpa only [haB,haK] using h₁
  exact ⟨a,n,haB,haK,haT,by rw [haJ]; exact he,by rw [haJ]; exact hex,hn,a.walk,a.bound p u hu h₁' hcost'⟩

set_option maxHeartbeats 800000 in
/-- Start from a supplied LP point and a supplied valid supplement.
Every rounding direction is chosen by the supplied deterministic rule.
No discounted-join epigraph or optimum is needed. The returned walk uses
exactly the join returned by the existing executable rounding loop. -/
theorem complete_from_tree_with_solver {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c (fun v => 3 * π v / 8) K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4))
    (p : Feasible g r x y) (hp : ∀ v, 0 ≤ π v)
    (u : E → ℚ) (hu : ∀ e, 0 ≤ u e)
    (ho : ∀ S : Finset V, r ∉ S → oddCut T S →
      1 ≤ mass (fun e => x e / 2 + u e) (g.cut S))
    (h₁ : (∑ e ∈ B, c e) + cost c u ≤ cost c x +
      ∑ v, if v ∈ K then 4 * (1 - y v) * (3 * π v / 8) else -(2 * y v * (3 * π v / 8))) :
    let b := d.second
    let U := b.active
    let l := fun e => c e - Second.load g U b.dur e
    ∀ pick, ExecutableLoopV6.DirectionRule g T l U b.dur pick →
      ∃ (a : Assembly g r c π (fun v => 3 * π v / 8)) (n : ℕ),
      a.B = B ∧ a.K = K ∧ a.T = T ∧
      ExecutableLoopV6.solve g U pick (fun e => x e / 2 + u e) = some (n,a.J) ∧
      ExactExecution g T l U b.dur (TwinStep.clip (fun e => x e / 2 + u e)) n a.J ∧
      n ≤ U.card + 1 ∧ Walk g r r a.W a.output ∧ value c π a.W a.output ≤ 3/2 * lp c π y x := by
  intro b U l pick rule
  obtain ⟨a,n,haB,haK,haT,he,hex,hn,hw,hb⟩ :=
    bound_from_tree_with_solver tree d p u hu ho h₁ pick rule
  refine ⟨a,n,haB,haK,haT,he,hex,hn,hw,hb.trans ?_⟩
  rw [lp,mul_add,mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro v _
  have h := mul_nonneg (sub_nonneg.mpr (p.hy1 v)) (hp v)
  split <;> linarith only [h]

/-- The existing supplement theorem supplies all hypotheses. This theorem's
supplement is existential; an executable implementation should use the
preceding theorem with its own certified computed supplement. -/
theorem complete_with_supplement_exists {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c (fun v => 3 * π v / 8) K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4))
    (p : Feasible g r x y) (hp : ∀ v, 0 ≤ π v) :
    let b := d.second
    let U := b.active
    let l := fun e => c e - Second.load g U b.dur e
    ∀ pick, ExecutableLoopV6.DirectionRule g T l U b.dur pick →
      ∃ (u : E → ℚ) (a : Assembly g r c π (fun v => 3 * π v / 8)) (n : ℕ),
      a.B = B ∧ a.K = K ∧ a.T = T ∧
      ExecutableLoopV6.solve g U pick (fun e => x e / 2 + u e) = some (n,a.J) ∧
      ExactExecution g T l U b.dur (TwinStep.clip (fun e => x e / 2 + u e)) n a.J ∧
      n ≤ U.card + 1 ∧ Walk g r r a.W a.output ∧ value c π a.W a.output ≤ 3/2 * lp c π y x := by
  intro b U l pick rule
  obtain ⟨u,hu,_,ho,h₁⟩ := GrowthV6.supplement tree p.hx p.hy0 p.hy1 p.hyr p.hcut
  obtain ⟨a,n,h⟩ := complete_from_tree_with_solver tree d p hp u hu ho h₁ pick rule
  exact ⟨u,a,n,h⟩

omit [DecidableEq E] in
/-- Comparison against every real feasible point, provided the actual LP
point supplied to the algorithm is optimal. -/
theorem against_real_from_optimal {W : Finset V} {n : E → ℕ}
    (hmin : ∀ x' y', RealFeasible g r x' y' → (lp c π y x : ℝ) ≤ realLP c π y' x')
    (hb : value c π W n ≤ 3/2 * lp c π y x) :
    ∀ x' y', RealFeasible g r x' y' → (value c π W n : ℝ) ≤ 3/2 * realLP c π y' x' := by
  intro x' y' p
  have hh : (value c π W n : ℝ) ≤ 3/2 * (lp c π y x : ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hb
  exact hh.trans (mul_le_mul_of_nonneg_left (hmin x' y' p) (by norm_num))


open Transfer TwoBudgets

/-- Strict transfer from the pointwise first walk. The ordinary metric
rounding theorem is an explicit premise, just as in v6. -/
theorem strict_from_assembly {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : MetricRounding V ε)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (p : Feasible g r x y)
    (a : Assembly g r c π (budget (ε/2) y π))
    (hfirst : value c π a.W a.output ≤ 3/2 * cost c x + ∑ v,
      if v ∈ a.K then 4 * (1-y v) * budget (ε/2) y π v
      else (1-y v / 4) * π v - 2 * y v * budget (ε/2) y π v) :
    ∃ W n, Walk g r r W n ∧ value c π W n ≤ (3/2 - ε^3/16) * lp c π y x := by
  let η := ε/2
  have heq : ε = 2*η := by unfold η; ring
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 := by unfold η; linarith
  have ha : value c π a.W a.output ≤
      3/2 * (cost c x + penalty y π) - η/(1+η) * lowPenalty η y π := by
    refine hfirst.trans ?_
    rw [mul_add,add_sub_assoc]
    exact add_le_add le_rfl (first_estimate hη.le y π a.K p.hy1 hp)
  obtain ⟨W,n,hw,hv,hl⟩ := route_of_metric conn hc he' metric r
    (high η y) (scale η x) (root_high hη.le p.hyr)
    (scale_nonneg (sub_pos.mpr hη') p.hx) (high_cuts (sub_pos.mpr hη') p.hcut)
  have hb : value c π W n ≤ (3/2 - η/2) * cost c x + lowPenalty η y π / η := by
    have hL : 0 ≤ cost c x := sum_nonneg fun e _ => mul_nonneg (hc e) (p.hx e)
    rw [cost_scale,heq] at hl
    have hh : (∑ v, if v ∈ W then (0 : ℚ) else π v) ≤ missedBound η y π := by
      apply sum_le_sum
      intro v _
      by_cases h : 1 - η ≤ y v
      · rw [ite_eq_left (hv (mem_high.mpr h)),ite_eq_left h]
      · rw [ite_eq_right h]; split; exact hp v; exact le_rfl
    exact add_le_add (hl.trans (travel hη' hL)) (hh.trans (missed hη y π hp))
  have hh := combine hη hη' (penalty_nonneg p.hy1 hp) (low_le η y π p.hy1 hp) ha hb
  rw [← heq] at hh
  by_cases h : value c π a.W a.output ≤ value c π W n
  · rw [min_eq_left h] at hh
    exact ⟨a.W,a.output,a.walk,hh⟩
  rw [min_eq_right (not_le.mp h).le] at hh
  exact ⟨W,n,hw,hh⟩

set_option maxHeartbeats 800000 in
/-- The strict variant from actual supplied first-growth data and exact loop.
The discounted join is computed pointwise, not globally optimized. -/
theorem strict_from_tree_with_solver {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : MetricRounding V ε)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (p : Feasible g r x y)
    {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c (budget (ε/2) y π) K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4))
    (u : E → ℚ) (hu : ∀ e, 0 ≤ u e)
    (ho : ∀ S : Finset V, r ∉ S → oddCut T S →
      1 ≤ mass (fun e => x e / 2 + u e) (g.cut S))
    (h₁ : (∑ e ∈ B, c e) + cost c u ≤ cost c x +
      ∑ v, if v ∈ K then 4 * (1 - y v) * budget (ε/2) y π v
      else -(2 * y v * budget (ε/2) y π v)) :
    let b := d.second
    let U := b.active
    let l := fun e => c e - Second.load g U b.dur e
    ∀ pick, ExecutableLoopV6.DirectionRule g T l U b.dur pick →
      ∃ (a : Assembly g r c π (budget (ε/2) y π)) (n : ℕ),
      a.B = B ∧ a.K = K ∧ a.T = T ∧
      ExecutableLoopV6.solve g U pick (fun e => x e / 2 + u e) = some (n,a.J) ∧
      ExactExecution g T l U b.dur (TwinStep.clip (fun e => x e / 2 + u e)) n a.J ∧
      n ≤ U.card + 1 ∧
      ∃ W n', Walk g r r W n' ∧ value c π W n' ≤ (3/2 - ε^3/16) * lp c π y x := by
  intro b U l pick rule
  obtain ⟨a,n,haB,haK,haT,hs,hex,hn,_,ha⟩ :=
    bound_from_tree_with_solver tree d p u hu ho h₁ pick rule
  exact ⟨a,n,haB,haK,haT,hs,hex,hn,strict_from_assembly he he' metric conn hc hp p a ha⟩

/-- Actual deterministic supplement computed by BFS and toggling for each
supplied threshold rescan, linked to the exact rounding execution. -/
theorem bound_from_rescans_with_solver {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4))
    (p : Feasible g r x y)
    (rs : ∀ t ∈ ExecutableSupplementV7.thresholdSet y,
      First.Rescan g tree.fam K (First.marks K y t) B)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hv : ∀ v, v ∈ vs)
    (heall : ∀ e, e ∈ es) :
    let b := d.second
    let U := b.active
    let l := fun e => c e - Second.load g U b.dur e
    let u := ExecutableSupplementV7.supplementFromRescans tree rs vs es hn hv heall
    ∀ pick, ExecutableLoopV6.DirectionRule g T l U b.dur pick →
      ∃ (a : Assembly g r c π β) (n : ℕ),
      a.B = B ∧ a.K = K ∧ a.T = T ∧
      ExecutableLoopV6.solve g U pick (fun e => x e / 2 + u e) = some (n,a.J) ∧
      ExactExecution g T l U b.dur (TwinStep.clip (fun e => x e / 2 + u e)) n a.J ∧
      n ≤ U.card + 1 ∧ Walk g r r a.W a.output ∧ value c π a.W a.output ≤ 3/2 * cost c x + ∑ v,
        if v ∈ a.K then 4 * (1-y v) * β v else (1-y v / 4) * π v - 2 * y v * β v := by
  intro b U l u pick rule
  obtain ⟨hu,_,ho,h₁⟩ :=
    ExecutableSupplementV7.supplementFromRescans_spec tree p.hx p.hy0 p.hy1 p.hyr p.hcut
      rs vs es hn hv heall
  exact bound_from_tree_with_solver tree d p u hu ho h₁ pick rule


/-- Actual deterministic supplement computed by BFS and toggling for each
supplied threshold rescan, linked to the exact rounding execution. -/
theorem complete_from_rescans_with_solver {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c (fun v => 3 * π v / 8) K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4))
    (p : Feasible g r x y) (hp : ∀ v, 0 ≤ π v)
    (rs : ∀ t ∈ ExecutableSupplementV7.thresholdSet y,
      First.Rescan g tree.fam K (First.marks K y t) B)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hv : ∀ v, v ∈ vs)
    (heall : ∀ e, e ∈ es) :
    let b := d.second
    let U := b.active
    let l := fun e => c e - Second.load g U b.dur e
    let u := ExecutableSupplementV7.supplementFromRescans tree rs vs es hn hv heall
    ∀ pick, ExecutableLoopV6.DirectionRule g T l U b.dur pick →
      ∃ (a : Assembly g r c π (fun v => 3 * π v / 8)) (n : ℕ),
      a.B = B ∧ a.K = K ∧ a.T = T ∧
      ExecutableLoopV6.solve g U pick (fun e => x e / 2 + u e) = some (n,a.J) ∧
      ExactExecution g T l U b.dur (TwinStep.clip (fun e => x e / 2 + u e)) n a.J ∧
      n ≤ U.card + 1 ∧ Walk g r r a.W a.output ∧ value c π a.W a.output ≤ 3/2 * lp c π y x := by
  intro b U l u pick rule
  obtain ⟨hu,_,ho,h₁⟩ :=
    ExecutableSupplementV7.supplementFromRescans_spec tree p.hx p.hy0 p.hy1 p.hyr p.hcut
      rs vs es hn hv heall
  exact complete_from_tree_with_solver tree d p hp u hu ho h₁ pick rule


/-- Actual deterministic supplement computed by BFS and toggling for each
supplied threshold rescan, linked to the exact rounding execution. -/
theorem strict_from_rescans_with_solver {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (metric : MetricRounding V ε)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (p : Feasible g r x y)
    {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c (budget (ε/2) y π) K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4))
    (rs : ∀ t ∈ ExecutableSupplementV7.thresholdSet y,
      First.Rescan g tree.fam K (First.marks K y t) B)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hv : ∀ v, v ∈ vs)
    (heall : ∀ e, e ∈ es) :
    let b := d.second
    let U := b.active
    let l := fun e => c e - Second.load g U b.dur e
    let u := ExecutableSupplementV7.supplementFromRescans tree rs vs es hn hv heall
    ∀ pick, ExecutableLoopV6.DirectionRule g T l U b.dur pick →
      ∃ (a : Assembly g r c π (budget (ε/2) y π)) (n : ℕ),
      a.B = B ∧ a.K = K ∧ a.T = T ∧
      ExecutableLoopV6.solve g U pick (fun e => x e / 2 + u e) = some (n,a.J) ∧
      ExactExecution g T l U b.dur (TwinStep.clip (fun e => x e / 2 + u e)) n a.J ∧
      n ≤ U.card + 1 ∧
      ∃ W n', Walk g r r W n' ∧ value c π W n' ≤ (3/2 - ε^3/16) * lp c π y x := by
  intro b U l u pick rule
  obtain ⟨hu,_,ho,h₁⟩ :=
    ExecutableSupplementV7.supplementFromRescans_spec tree p.hx p.hy0 p.hy1 p.hyr p.hcut
      rs vs es hn hv heall
  exact strict_from_tree_with_solver he he' metric conn hc hp p tree d u hu ho h₁ pick rule


end PCTSP.Model.PointwiseV7


