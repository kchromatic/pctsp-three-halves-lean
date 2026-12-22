module

public import PCTSP.First
public import PCTSP.FinishScan

@[expose] public section

/-!
Manuscript v6 sections 4.3, 5 and 7.3. The indicators used by the paper
are degree/root indicators, not entering-edge counts. We derive the charging
rule via the orientation certificates already produced by the growth-history
proof. This is equivalent to counting at each whole-stage partition, and
also works for arbitrary subsets of the unblocked edges. No additional
structural or optimization assumptions are introduced in the applications.
-/
namespace PCTSP.GrowthV6
open Finset First
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {F B I : Finset E} {R C : Finset V}

/-- The undirected degree d_C of manuscript Section 4.3. -/
def d (g : Graph V E) (F : Finset E) (C : Finset V) : ℕ := (F ∩ g.cut C).card

/-- The indicator q_C: crossing, and containing no root. -/
def q (g : Graph V E) (F : Finset E) (R C : Finset V) : ℕ :=
  if Disjoint R C ∧ 0 < d g F C then 1 else 0

lemma q_le_one : q g F R C ≤ 1 := by
  unfold q
  split <;> omega

lemma q_pos : q g F R C = 1 ↔ Disjoint R C ∧ 0 < d g F C := by
  unfold q
  split <;> simp_all

lemma q_zero (h : ¬ Disjoint R C) : q g F R C = 0 := by simp [q,h]

lemma q_no_cross (h : d g F C = 0) : q g F R C = 0 := by simp [q,h]

lemma entry_le_q (head : E → V) (one : enter g F head C ≤ 1)
    (zero : ¬ Disjoint R C → enter g F head C = 0) :
    enter g F head C ≤ q g F R C := by
  by_cases hr : Disjoint R C
  · by_cases hc : 0 < d g F C
    · simpa [q,hr,hc] using one
    · have h := enter_le (g := g) (F := F) (head := head) (C := C)
      change enter g F head C ≤ d g F C at h
      have hd : d g F C = 0 := by omega
      rw [q_no_cross hd]
      omega
  · simp [q,hr,zero hr]

/-- The counting inequality follows from the one-entrance certificate
on each component. 'equal' asserts that each vertex belongs to the same
number of parts (in a partition this number is exactly one). -/
theorem counting (P : Finset (Finset V)) (head : E → V)
    (equal : ∀ u v : V,
      (∑ C ∈ P, if u ∈ C then (1:ℚ) else 0) = ∑ C ∈ P, if v ∈ C then 1 else 0)
    (ends : ∀ e ∈ F, head e = g.a e ∨ head e = g.b e)
    (one : ∀ C ∈ P, enter g F head C ≤ 1)
    (zero : ∀ C ∈ P, ¬ Disjoint R C → enter g F head C = 0) :
    ∑ C ∈ P, (d g F C : ℚ) ≤ 2 * ∑ C ∈ P, (q g F R C : ℚ) := by
  have h := conservation g P (fun _ => 1) F head equal ends
  simp only [one_mul, imbalance, sum_sub_distrib, ← mul_sum] at h
  have hsum : ∑ C ∈ P, (enter g F head C : ℚ) ≤ ∑ C ∈ P, (q g F R C : ℚ) := by
    refine sum_le_sum fun C hC => ?_
    exact_mod_cast entry_le_q head (one C hC) (zero C hC)
  unfold d
  linarith

/-- The counting inequality at a genuine partition, as in Lemma 4.3.
The unique-part hypothesis gives the unit-lifetime conservation law. -/
theorem partition_counting (P : Finset (Finset V)) (head : E → V)
    (cover : ∀ v, ∃ C ∈ P, v ∈ C)
    (unique : ∀ C ∈ P, ∀ D ∈ P, ∀ v ∈ C, v ∈ D → C = D)
    (ends : ∀ e ∈ F, head e = g.a e ∨ head e = g.b e)
    (one : ∀ C ∈ P, enter g F head C ≤ 1)
    (zero : ∀ C ∈ P, ¬ Disjoint R C → enter g F head C = 0) :
    ∑ C ∈ P, (d g F C : ℚ) ≤ 2 * ∑ C ∈ P, (q g F R C : ℚ) := by
  have unit (v : V) : (∑ C ∈ P, if v ∈ C then (1:ℚ) else 0) = 1 := by
    obtain ⟨A,hA,hv⟩ := cover v
    have h : P.filter (fun C => v ∈ C) = {A} := by
      ext C
      simp only [mem_filter,mem_singleton]
      constructor
      · intro hc
        exact unique C hc.1 A hA v hc.2 hv
      · rintro rfl
        exact ⟨hA,hv⟩
    rw [← sum_filter,h]
    simp
  exact counting P head (fun u v => (unit u).trans (unit v).symm) ends one zero

/-- Combined charging rule with two root sets. Common edges are counted
with multiplicity. The second forest is allowed to be empty. -/
theorem charge_two (c : E → ℚ) (fam : Finset (Finset V))
    (elapsed grow : Finset V → ℚ) (A B : Finset E) (R S : Finset V) (a b : E → V)
    (equal : ∀ u v : V, (∑ C ∈ fam, if u ∈ C then elapsed C else 0) =
      ∑ C ∈ fam, if v ∈ C then elapsed C else 0)
    (hn : ∀ C ∈ fam, 0 ≤ grow C) (short : ∀ C ∈ fam, grow C ≤ elapsed C)
    (tightA : ∀ e ∈ A, c e = ∑ C ∈ fam, if e ∈ g.cut C then grow C else 0)
    (tightB : ∀ e ∈ B, c e = ∑ C ∈ fam, if e ∈ g.cut C then grow C else 0)
    (endsA : ∀ e ∈ A, a e = g.a e ∨ a e = g.b e)
    (endsB : ∀ e ∈ B, b e = g.a e ∨ b e = g.b e)
    (oneA : ∀ C ∈ fam, enter g A a C ≤ 1)
    (oneB : ∀ C ∈ fam, enter g B b C ≤ 1)
    (zeroA : ∀ C ∈ fam, ¬ Disjoint R C → enter g A a C = 0)
    (zeroB : ∀ C ∈ fam, ¬ Disjoint S C → enter g B b C = 0)
    (balance : ∀ C ∈ fam, grow C < elapsed C →
      2 * (q g A R C + q g B S C) ≤ d g A C + d g B C) :
    (∑ e ∈ A, c e) + (∑ e ∈ B, c e) ≤
      2 * ∑ C ∈ fam, grow C * ((q g A R C : ℚ) + q g B S C) := by
  let diff := fun C => (d g A C : ℚ) + d g B C - 2 * ((q g A R C : ℚ) + q g B S C)
  have consA := conservation g fam elapsed A a equal endsA
  have consB := conservation g fam elapsed B b equal endsB
  have hdiff : ∑ C ∈ fam, elapsed C * diff C ≤ 0 := by
    have h : ∑ C ∈ fam, elapsed C * diff C ≤
        ∑ C ∈ fam, elapsed C * (imbalance g A a C + imbalance g B b C) := by
      refine sum_le_sum fun C hC => mul_le_mul_of_nonneg_left ?_ ((hn C hC).trans (short C hC))
      have ha : (enter g A a C : ℚ) ≤ q g A R C := by
        exact_mod_cast entry_le_q a (oneA C hC) (zeroA C hC)
      have hb : (enter g B b C : ℚ) ≤ q g B S C := by
        exact_mod_cast entry_le_q b (oneB C hC) (zeroB C hC)
      unfold diff d imbalance
      linarith
    simpa only [mul_add,sum_add_distrib,consA,consB,add_zero] using h
  have hg : ∑ C ∈ fam, grow C * diff C ≤ 0 := by
    refine le_trans (b := ∑ C ∈ fam, elapsed C * diff C) ?_ hdiff
    refine sum_le_sum fun C hC => ?_
    rcases (short C hC).eq_or_lt with he | hl
    · rw [he]
    · apply mul_le_mul_of_nonneg_right hl.le
      have hb : 2 * ((q g A R C : ℚ) + q g B S C) ≤ (d g A C : ℚ) + d g B C := by
        exact_mod_cast balance C hC hl
      unfold diff
      linarith
  have he : (∑ C ∈ fam, grow C * diff C) =
      (∑ C ∈ fam, grow C * (d g A C : ℚ)) + (∑ C ∈ fam, grow C * (d g B C : ℚ)) -
      2 * ∑ C ∈ fam, grow C * ((q g A R C : ℚ) + q g B S C) := by
    calc
      _ = ∑ C ∈ fam, (grow C * (d g A C : ℚ) + grow C * (d g B C : ℚ) -
          2 * (grow C * ((q g A R C : ℚ) + q g B S C))) := by
        refine sum_congr rfl fun C _ => ?_
        unfold diff
        ring
      _ = _ := by simp only [sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [he] at hg
  rw [tight_cost g c fam grow A tightA,tight_cost g c fam grow B tightB]
  unfold d at hg
  linarith

section Tree
variable [Fintype V] {r : V} {c x : E → ℚ} {β y : V → ℚ}
         {K T R' : Finset V} {B' : Finset E}
variable (a : First.Trace g r c β K T B')

/-- Exact fourth-crossing assertion of Claim 5.2, with undirected
indicators even when cancellation leaves a rootless component of I. -/
theorem fourth (p : First.Copies a R') (hr : r ∈ R') (C : Finset V)
    (hC : C ∈ a.fam) (fr : a.grow C < a.elapsed C) :
    2 * (q g B' {r} C + q g p.I R' C) ≤ d g B' C + d g p.I C := by
  by_cases hrc : r ∈ C
  · have h1 : ¬ Disjoint ({r} : Finset V) C := fun h => disjoint_left.mp h (mem_singleton_self _) hrc
    have h2 : ¬ Disjoint R' C := fun h => disjoint_left.mp h hr hrc
    simp [q_zero h1,q_zero h2]
  by_cases hd : Disjoint K C
  · have zero (A : Finset E) (ha : A ⊆ B') : d g A C = 0 := by
      unfold d
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨hea,hec⟩ := mem_inter.mp he
      obtain ⟨ha,hb⟩ := a.support e (ha hea)
      simp [Graph.cut, disjoint_left.mp hd ha, disjoint_left.mp hd hb] at hec
    simp [q_no_cross (zero B' (Subset.refl _)),q_no_cross (zero p.I p.sub)]
  have hb : 2 ≤ d g B' C := a.frozen C hC fr hrc hd
  have h1 : q g B' {r} C ≤ 1 := q_le_one
  have h2 : q g p.I R' C ≤ 1 := q_le_one
  by_cases hi : q g p.I R' C = 0
  · omega
  have hp : q g p.I R' C = 1 := by omega
  obtain ⟨hroot,hcross⟩ := q_pos.mp hp
  have hpar : d g B' C % 2 = d g p.I C % 2 := (a.parity C).trans (p.parity C hroot).symm
  omega

/-- The budget bound from v6 Appendix of Section 5, using precisely the
paper's q_C rather than the old entering-edge counts. -/
theorem per_threshold {t : ℚ} (p : First.Copies a (First.marks K y t))
    (hr : r ∈ First.marks K y t) :
    (∑ e ∈ B', c e) + (∑ e ∈ p.I, c e) ≤
      ∑ v, a.debit v * First.rate K y t v := by
  have h := charge_two (g := g) c a.fam a.elapsed a.grow B' p.I {r} (First.marks K y t)
    a.head p.head a.equal a.nonneg a.short a.tight (fun e he => a.tight e (p.sub he))
    a.ends p.ends a.one p.one
    (fun C hC h => a.zero C hC (by simpa [disjoint_singleton_left] using h))
    p.zero (fourth a p hr)
  refine le_trans h ?_
  simp only [First.Trace.debit,sum_mul]
  rw [sum_comm (s := univ),mul_sum]
  refine sum_le_sum fun C hC => ?_
  by_cases hrc : r ∈ C
  · have h1 : ¬ Disjoint ({r} : Finset V) C := fun h => disjoint_left.mp h (mem_singleton_self _) hrc
    have h2 : ¬ Disjoint (First.marks K y t) C := fun h => disjoint_left.mp h hr hrc
    simp only [q_zero h1,q_zero h2,Nat.cast_zero,add_zero,mul_zero]
    refine sum_nonneg fun v _ => mul_nonneg (a.positive C hC v) ?_
    unfold First.rate
    split_ifs <;> norm_num
  have hp := a.paid C hC
  rw [ite_eq_right hrc] at hp
  rw [← hp,sum_mul,mul_sum]
  refine sum_le_sum fun v _ => ?_
  rcases (a.positive C hC v).eq_or_lt with hv | hv
  · simp [← hv]
  by_cases hK : v ∈ K
  · have h1 : (q g B' {r} C : ℚ) ≤ 1 := by exact_mod_cast q_le_one (g := g) (F := B') (R := {r}) (C := C)
    have h2 : (q g p.I (First.marks K y t) C : ℚ) ≤ 1 := by exact_mod_cast q_le_one (g := g) (F := p.I) (R := First.marks K y t) (C := C)
    by_cases hlow : y v < t
    · have hh : 2 * ((q g B' {r} C : ℚ) + q g p.I (First.marks K y t) C) ≤ First.rate K y t v := by
        simp [First.rate,hK,hlow]
        linarith
      calc
        2 * (a.pay C v * ((q g B' {r} C : ℚ) + q g p.I (First.marks K y t) C)) =
            a.pay C v * (2 * ((q g B' {r} C : ℚ) + q g p.I (First.marks K y t) C)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh hv.le
    have hR : v ∈ First.marks K y t := mem_filter.mpr ⟨hK,le_of_not_gt hlow⟩
    have hh : ¬ Disjoint (First.marks K y t) C := fun d => disjoint_left.mp d hR (a.member C hC v hv)
    simp only [First.rate,ite_eq_left hK,ite_eq_right hlow,add_zero,q_zero hh,Nat.cast_zero]
    nlinarith only [h1,hv.le,mul_le_mul_of_nonneg_left h1 hv.le]
  · have hd := a.outside C hC v hK hv
    have zero (A : Finset E) (ha : A ⊆ B') : d g A C = 0 := by
      unfold d
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨hea,hec⟩ := mem_inter.mp he
      obtain ⟨ha,hb⟩ := a.support e (ha hea)
      simp [Graph.cut, disjoint_left.mp hd ha, disjoint_left.mp hd hb] at hec
    simp [First.rate,hK,q_no_cross (zero B' (Subset.refl _)),q_no_cross (zero p.I p.sub)]
include a in
/-- Finite weighted average of threshold copies derived by the undirected
charge. The weighted-load and threshold-cover arguments are unchanged. -/
theorem supplement (hx : ∀ e, 0 ≤ x e) (hy0 : ∀ v, 0 ≤ y v)
    (hy1 : ∀ v, y v ≤ 1) (hyr : y r = 1)
    (hcut : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ mass x (g.cut S)) :
    ∃ u : E → ℚ, (∀ e, 0 ≤ u e) ∧ (∀ e ∉ B', u e = 0) ∧
      (∀ S : Finset V, r ∉ S → oddCut T S →
        1 ≤ mass (fun e => x e / 2 + u e) (g.cut S)) ∧
      (∑ e ∈ B', c e) + cost c u ≤ cost c x +
        ∑ v, if v ∈ K then 4 * (1 - y v) * β v else -(2 * y v * β v) := by
  obtain ⟨Q, w, hQ, hw, htotal, htail⟩ := First.thresholds y hy0 hy1
  have ht (t : ℚ) : ∃ I : Finset E, t ≤ 1 → I ⊆ B' ∧
      (∀ S : Finset V, Disjoint (First.marks K y t) S →
        (I ∩ g.cut S).card % 2 = (T ∩ S).card % 2) ∧
      (∑ e ∈ B', c e) + (∑ e ∈ I, c e) ≤ ∑ v, a.debit v * First.rate K y t v := by
    by_cases h : t ≤ 1
    · have hr : r ∈ First.marks K y t := mem_filter.mpr ⟨a.root,by rwa [hyr]⟩
      obtain ⟨p⟩ := First.selectCopies a (filter_subset _ _) hr
      exact ⟨p.I,fun _ => ⟨p.sub,p.parity,per_threshold a p hr⟩⟩
    exact ⟨∅,fun h' => (h h').elim⟩
  obtain ⟨I, hi⟩ := Classical.skolem.mp ht
  refine ⟨First.mix Q w I, ?_, ?_, ?_, ?_⟩
  · intro e
    exact sum_nonneg fun t _ => by split <;> [exact hw t; exact le_rfl]
  · intro e he
    exact sum_eq_zero fun t ht => ite_eq_right (fun h => he ((hi t (hQ t ht)).1 h))
  · exact First.cover hcut hw htail fun t ht => (hi t (hQ t ht)).2.1
  · refine le_trans (First.meanCost a.debit hw htotal htail
      (fun t ht => (hi t (hQ t ht)).2.2)) ?_
    refine le_trans ?_ (add_le_add (First.weightedLoad a hx hcut) le_rfl)
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases hv : v ∈ K
    · rw [ite_eq_left hv,ite_eq_left hv]
      have hbudget : a.debit v ≤ β v := a.budget v
      have hh := mul_le_mul_of_nonneg_left hbudget (sub_nonneg.mpr (hy1 v))
      linarith
    · have hbudget : a.debit v = β v := a.spent v hv
      rw [ite_eq_right hv,ite_eq_right hv,hbudget]
      exact le_of_eq (by ring)
end Tree

section Second
variable [Fintype V] {K W R' : Finset V} {c : E → ℚ} {π : V → ℚ}
    {J : E → ℚ} {F' : Finset E} {head : E → V}
    {growth : Second.Growth g K c π}
variable (s : Second.Scanned growth J R' W F' head)
include s

/-- The attachment inequality of Claim 7.1 with the manuscript indicator. -/
theorem attachment : cost c (Model.ind F') ≤ 2 * ∑ S ∈ growth.active,
      growth.dur S * (q g F' R' S : ℚ) := by
  refine s.attachment.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (growth.dur_pos S (mem_filter.mp hS).1)
  exact_mod_cast entry_le_q head (s.one S (mem_filter.mp hS).1)
    (fun h => s.zero S (mem_filter.mp hS).1 (fun hd => h hd.symm))

/-- All payments of an omitted vertex occur in omitted sets; in the reverse
 direction every payment within an omitted set comes from an omitted vertex.
 This proves the exact omission identity of Claim 7.1. -/
theorem omitted : (∑ v, if v ∈ W then (0 : ℚ) else π v) =
      4 * ∑ S ∈ growth.active, (if Disjoint S W then growth.dur S else 0) := by
  let data := s.toData
  rw [data.missed_eq,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  by_cases hw : Disjoint S W
  · rw [ite_eq_left hw]
    change data.missed S = 4 * data.dur S
    rw [← data.time S hS]
    unfold Second.Data.missed
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ W
    · have hn : v ∉ S := fun hs => disjoint_left.mp hw hs hv
      simp [hv,data.payLocal S hS v hn]
    · simp [hv]
  · rw [ite_eq_right hw,data.missed_zero S hS hw,mul_zero]

/-- The three indicators in Claim 7.2 are mutually exclusive. -/
theorem exclusive (rooted : Scan.Rooted g W R' F') (C : Finset V) :
    let j : ℕ := if 0 < mass J (g.cut C) then 1 else 0
    let f := q g F' R' C
    let o : ℕ := if Disjoint C W then 1 else 0
    j + f + o ≤ 1 := by
  have hq : q g F' R' C ≤ 1 := q_le_one
  have hcross : 0 < d g F' C → ¬ Disjoint C W := by
    intro h hd
    obtain ⟨e,he⟩ := card_pos.mp h
    obtain ⟨ha,hb⟩ := rooted.supp e (mem_inter.mp he).1
    rcases (mem_filter.mp (mem_inter.mp he).2).2 with h|h
    · exact disjoint_left.mp hd h.1 ha
    · exact disjoint_left.mp hd h.1 hb
  dsimp
  by_cases hj : 0 < mass J (g.cut C)
  · have hn : ¬ ∀ e ∈ g.cut C, J e = 0 := by
      intro h
      have he : mass J (g.cut C) = 0 := sum_eq_zero h
      linarith
    push_neg at hn
    obtain ⟨e,he,hne⟩ := hn
    obtain ⟨ha,hb⟩ := s.endsJ e hne
    have hr : ¬ Disjoint R' C := by
      intro hd
      rcases (mem_filter.mp he).2 with h|h
      · exact disjoint_left.mp hd ha h.1
      · exact disjoint_left.mp hd hb h.1
    have hw : ¬ Disjoint C W := fun hd => hr ((hd.mono_right s.marks).symm)
    simp [hj,q_zero hr,hw]
  by_cases hw : Disjoint C W
  · have hC : d g F' C = 0 := by
      by_contra hn
      exact hcross (Nat.pos_of_ne_zero hn) hw
    simp [hj,hw,q_no_cross hC]
  · simpa [hj,hw] using hq
/-- The accounting of Section 7 using j_C, f_C and o_C exclusively.
The ordinary attachment/entry upper bound is not used as an assumption. -/
theorem parity_bound (rooted : Scan.Rooted g W R' F') {y : V → ℚ} {z : E → ℚ}
    (hy : ∀ v, y v ≤ 1)
    (hz : ∀ S : Finset V, Disjoint S K → ∀ v ∈ S, y v ≤ mass z (g.cut S))
    (hJ : ∀ S ∈ growth.active, mass J (g.cut S) = 0 ∨ 2 ≤ mass J (g.cut S))
    (hfrac : s.toData.obj J ≤ s.toData.obj z) :
    cost c (fun e => J e + 2 * Model.ind F' e) + (∑ v, if v ∈ W then 0 else π v) ≤
      cost c z + ∑ v, if v ∈ K then 0 else (1-y v / 4) * π v := by
  let data := s.toData
  have hpoint (S : Finset V) (hs : S ∈ growth.active) :
      data.credit S + 4*(growth.dur S * (q g F' R' S : ℚ)) +
        4*(if Disjoint S W then growth.dur S else 0) ≤
      data.restore z S + ∑ v, data.pay S v * (4-y v) := by
    have he := exclusive s rooted S
    have hn := growth.dur_pos S (mem_filter.mp hs).1
    let j : ℕ := if 0 < mass J (g.cut S) then 1 else 0
    let o : ℕ := if Disjoint S W then 1 else 0
    have he' : j + q g F' R' S + o ≤ 1 := he
    have hlin : (2*(j : ℚ) + 4*(q g F' R' S : ℚ) + 4*(o : ℚ)) ≤ 4 := by
      have hh : (j : ℚ) + (q g F' R' S : ℚ) + (o : ℚ) ≤ 1 := by exact_mod_cast he'
      linarith only [hh,Nat.cast_nonneg (α := ℚ) j]
    have hj : data.credit S = growth.dur S * (2*(j : ℚ)) := by
      unfold Second.Data.credit j data
      change (if 0 < mass J (g.cut S) then 2 * growth.dur S else 0) = _
      split_ifs <;> simp; ring
    have ho : (if Disjoint S W then growth.dur S else 0) = growth.dur S * (o : ℚ) := by
      unfold o
      split_ifs <;> simp
    have hsum : (∑ v, data.pay S v * (4-y v)) = data.dur S * 4 - ∑ v, data.pay S v * y v := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib,← sum_mul,data.time S hs]
    have hreb := data.rebate S hs hy hz
    have hh := mul_le_mul_of_nonneg_left hlin hn
    rw [hj,ho,hsum]
    change _ ≤ data.restore z S + (growth.dur S * 4 - ∑ v, data.pay S v * y v)
    linarith only [hh,hreb]
  have hsum := sum_le_sum (s := growth.active) fun S hS => hpoint S hS
  simp only [sum_add_distrib,← mul_sum] at hsum
  have hcost : cost c (fun e => J e + 2 * Model.ind F' e) = cost c J + 2 * cost c (Model.ind F') := by
    unfold cost
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  have hh : cost c J = data.obj J + ∑ S ∈ growth.active, data.credit S := data.hit_eq hJ
  have hzz : cost c z = data.obj z + ∑ S ∈ growth.active, data.restore z S := data.cost_eq z
  have hpay : (∑ S ∈ growth.active, ∑ v, data.pay S v * (4-y v)) ≤
      ∑ v, if v ∈ K then 0 else (1-y v / 4) * π v := data.vertex_charges hy
  change data.obj J ≤ data.obj z at hfrac
  linarith only [hcost,hh,hzz,hfrac,hsum,attachment s,omitted s,hpay]
end Second
end PCTSP.GrowthV6
