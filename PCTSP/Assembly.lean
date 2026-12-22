module

public import PCTSP.First
public import PCTSP.Walk
public import PCTSP.Optimize
public import PCTSP.Prune
public import PCTSP.SecondScan
public import PCTSP.Transfer

@[expose] public section

/-! Construct a walk from a first tree, a minimal discounted join, and
the second scan. Combine both estimates against the *same* LP point. -/
namespace PCTSP.Model
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {r : V} {K T W : Finset V} {B J F : Finset E}

def marks (g : Graph V E) (K : Finset V) (J : Finset E) :=
  K ∪ (J.image g.a ∪ J.image g.b)

def mult (B J F : Finset E) (e : E) : ℕ :=
  (if e ∈ B then 1 else 0) + (if e ∈ J then 1 else 0) + 2 * (if e ∈ F then 1 else 0)

omit [Fintype E] in
lemma mult_sum (H B J F : Finset E) :
    ∑ e ∈ H, mult B J F e = (B ∩ H).card + (J ∩ H).card + 2 * (F ∩ H).card := by
  simp [mult,sum_add_distrib,← mul_sum,Finset.sum_boole,inter_comm,mul_comm]

lemma mult_cost (c : E → ℚ) (B J F : Finset E) :
    cost c (counts (mult B J F)) =
      (∑ e ∈ B, c e) + cost c (fun e => ind J e + 2 * ind F e) := by
  rw [← cost_ind]
  unfold cost
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [counts,mult,ind, mul_add, add_assoc]

omit [DecidableEq E] in
lemma path_cut {A : Finset E} {u w : V} (path : First.Reach g A u w)
    (S : Finset V) (hu : u ∈ S) (hw : w ∉ S) : ∃ e ∈ A, e ∈ g.cut S := by
  induction path with
  | refl => exact (hw hu).elim
  | @step v u w e he hed _ ih =>
    by_cases h : u ∈ S
    · exact ih h hw
    · exact ⟨e,he,(adj_cross hed S).mpr (.inl ⟨hu,h⟩)⟩

variable [Fintype V] {c x : E → ℚ} {π β y : V → ℚ}

structure Run (g : Graph V E) (r : V) (c : E → ℚ) (π β : V → ℚ) where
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
  best : Best g T scan.toData.reduced grow.active grow.dur J
  minimal : Minimal g T J
  uniform : ∀ z : E → ℚ, (∀ e, 0 ≤ z e) → (∀ S, oddCut T S → 1 ≤ mass z (g.cut S)) →
    scan.toData.obj (ind J) ≤ scan.toData.obj z

namespace Run
variable (a : Run g r c π β)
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
          exact a.minimal.reaches a.best.1 S (hk.mono_right a.tree.terminals) he (.inl hi)
        · obtain ⟨e,he,rfl⟩ := mem_image.mp h
          exact a.minimal.reaches a.best.1 S (hk.mono_right a.tree.terminals) he (.inr hi)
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
    have h' := a.best.1 S
    omega

theorem walk : Walk g r r a.W a.output := a.tour.euler

omit a [DecidableEq E] in
private theorem halves (x u c : E → ℚ) :
    cost c (fun e => x e / 2 + u e) = cost c x / 2 + cost c u := by
  simp [cost,mul_add,← mul_div_assoc,sum_add_distrib,Finset.sum_div]

/-- Joint estimate for arbitrary first-run budgets. -/
theorem bound (_ej : JoinDomination g a.T) (p : Feasible g r x y) :
    value c π a.W a.output ≤ 3/2 * cost c x + ∑ v,
      if v ∈ a.K then 4 * (1 - y v) * β v
      else (1 - y v / 4) * π v - 2 * y v * β v := by
  obtain ⟨u,hu,_,ho,h₁⟩ := First.supplement a.tree p.hx p.hy0 p.hy1 p.hyr p.hcut
  let z := fun e => x e / 2 + u e
  have hz : ∀ e, 0 ≤ z e := fun e => add_nonneg (div_nonneg (p.hx e) (by norm_num)) (hu e)
  have hc : ∀ S, oddCut a.T S → 1 ≤ mass z (g.cut S) := by
    intro S h
    by_cases hr : r ∈ S
    · have h' := both_shores (Join.even a.best.1) h
      simpa only [compl_cut] using ho Sᶜ (by simp [hr]) h'
    · exact ho S hr h
  have hm := a.uniform z hz hc
  have h₂ := Second.bound a.scan.toData p.hy1 (z := z) (by
    intro S hS v hv
    have hc' := p.hcut S (fun hr => disjoint_left.mp hS hr a.tree.root) v hv
    have hpos : 0 ≤ mass u (g.cut S) := sum_nonneg fun e _ => hu e
    unfold z mass at *
    rw [sum_add_distrib,← Finset.sum_div]
    linarith only [hc',hpos]) hm
  have hsum : (∑ v, if v ∈ a.K then 4 * (1 - y v) * β v else -(2 * y v * β v)) +
      (∑ v, if v ∈ a.K then 0 else (1 - y v / 4) * π v) =
      ∑ v, if v ∈ a.K then 4 * (1 - y v) * β v
        else (1 - y v / 4) * π v - 2 * y v * β v := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _; split <;> ring
  unfold value output
  rw [mult_cost,← hsum]
  have hz' : cost c z = cost c x / 2 + cost c u := halves x u c
  linarith only [h₁,h₂,hz']

end Run

/-- Uniform-budget form: a fixed output is compared with every feasible
fractional point, including points not used to define the run. -/
theorem three_halves (a : Run g r c π (fun v => 3 * π v / 8))
    (ej : JoinDomination g a.T) (hp : ∀ v, 0 ≤ π v) :
    Walk g r r a.W a.output ∧
    ∀ x y, Feasible g r x y → value c π a.W a.output ≤ 3/2 * lp c π y x := by
  refine ⟨a.walk,fun x y p => (a.bound ej p).trans ?_⟩
  rw [lp,mul_add,mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro v _
  have h := mul_nonneg (sub_nonneg.mpr (p.hy1 v)) (hp v)
  split <;> linarith only [h]

theorem against_walk (a : Run g r c π (fun v => 3 * π v / 8))
    (ej : JoinDomination g a.T) (hp : ∀ v, 0 ≤ π v)
    {U : Finset V} {n : E → ℕ} (h : Walk g r r U n) :
    value c π a.W a.output ≤ 3/2 * value c π U n := by
  rw [← lp_value (W := U) (n := n)]
  exact (three_halves a ej hp).2 _ _ h.tour.feasible

end PCTSP.Model
