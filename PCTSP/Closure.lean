module

public import PCTSP.Route
public import PCTSP.Split

@[expose] public section

/-!
# Metric closure and expansion of tours

Distances are attained even with zero-length edges. A rounding estimate
assumed for positive finite metrics on at least three terminals extends
to pseudometrics by perturbation. Tours are then expanded into labelled
walks; no implicit metric-closure oracle is assumed on the original graph.
-/

namespace PCTSP.Model
open Finset
variable {V E : Type}

/-- Cut connectivity of the finite input graph. -/
def Connected [DecidableEq V] [Fintype V] [Fintype E] (g : Graph V E) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty

def pairs (V : Type) : Graph V (V × V) := ⟨Prod.fst, Prod.snd⟩

def pairCost (d : V → V → ℚ) (e : V × V) := d e.1 e.2

/-- External finite metric TSP rounding statement. The two orientations
are parallel undirected labels; the subtour vector vanishes outside H.
This hypothesis concerns only positive metrics and at least three cities. -/
def MetricRounding (V : Type) [DecidableEq V] [Fintype V] (ε : ℚ) : Prop :=
  ∀ d : V → V → ℚ, Split.Metric d → (∀ u v, u ≠ v → 0 < d u v) →
  ∀ (H : Finset V) (q : V × V → ℚ), 2 < H.card → Split.Subtour H q →
  ∀ r ∈ H, ∃ n, Walk (pairs V) r r H n ∧
    cost (pairCost d) (counts n) ≤ (3/2 - ε) * Split.length d q

/-- Below any given bound, a finite family of nonnegative rational
lengths has just finitely many possible sums with integer multiplicities. -/
private theorem finite_lengths (c : E → ℚ) (hc : ∀ e, 0 ≤ c e)
    (B : ℚ) (A : Finset E) :
    ∃ L : Finset ℚ, ∀ n : E → ℕ, (∑ e ∈ A, c e * n e) ≤ B →
      (∑ e ∈ A, c e * n e) ∈ L := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨{0}, by simp⟩
  | @insert e A he ih =>
    obtain ⟨L, hL⟩ := ih
    let N := ⌊B / c e⌋₊ + 1
    refine ⟨(range N).biUnion (fun k => L.image (fun l => c e * k + l)), ?_⟩
    intro n hb
    rw [sum_insert he] at hb ⊢
    have hne := mul_nonneg (hc e) (Nat.cast_nonneg (α := ℚ) (n e))
    have hsum : 0 ≤ ∑ i ∈ A, c i * n i :=
      sum_nonneg fun i _ => mul_nonneg (hc i) (Nat.cast_nonneg _)
    have hl := hL n (by linarith)
    rcases (hc e).eq_or_lt with hz | hp
    · exact mem_biUnion.mpr ⟨0,mem_range.mpr (Nat.zero_lt_succ _),
        mem_image.mpr ⟨_,hl,by simp [← hz]⟩⟩
    have hle : (n e : ℚ) ≤ B / c e := (le_div_iff₀ hp).mpr (by linarith)
    exact mem_biUnion.mpr ⟨n e,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)),
      mem_image.mpr ⟨_,hl,rfl⟩⟩

variable [Fintype E]

private theorem attained (c : E → ℚ) (hc : ∀ e, 0 ≤ c e)
    (P : (E → ℕ) → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → cost c (counts n) ≤ cost c (counts m) := by
  classical
  obtain ⟨n, hn⟩ := h
  obtain ⟨L, hL⟩ := finite_lengths c hc (cost c (counts n)) univ
  let S := L.filter fun l => ∃ m, P m ∧ cost c (counts m) = l
  have hn' : cost c (counts n) ∈ S := mem_filter.mpr ⟨hL n le_rfl, n, hn, rfl⟩
  obtain ⟨l, hl, hmin⟩ := S.exists_min_image id ⟨_, hn'⟩
  obtain ⟨m, hm, rfl⟩ := (mem_filter.mp hl).2
  refine ⟨m, hm, ?_⟩
  intro k hk
  rcases le_total (cost c (counts k)) (cost c (counts n)) with h | h
  · exact hmin _ (mem_filter.mpr ⟨hL k h,k,hk,rfl⟩)
  · exact (hmin _ hn').trans h

private theorem added (c : E → ℚ) (m n : E → ℕ) :
    cost c (counts (m + n)) = cost c (counts m) + cost c (counts n) := by
  simp [cost,counts,mul_add,sum_add_distrib]

variable [DecidableEq E] [DecidableEq V] [Fintype V]
variable {g : Graph V E} {c : E → ℚ} {r s : V} {H : Finset V} {d : V → V → ℚ}

private theorem single_cost (c : E → ℚ) (e : E) : cost c (counts (unitEdge e)) = c e := by
  simp [cost, counts, unitEdge]

omit [Fintype E] [Fintype V] in
private theorem backwards {W : Finset V} {n : E → ℕ} (a : Walk g r s W n) :
    ∃ U, Walk g s r U n := by
  induction a with
  | stay v => exact ⟨_, Walk.stay v⟩
  | @step v u w e D k h _ ih =>
    obtain ⟨U, ha⟩ := ih
    have h' : Adj g e u v := h.symm
    rw [add_comm]
    exact ⟨_, ha.append (Walk.one h')⟩

private theorem reachable (hconn : Connected g) (r s : V) :
    ∃ n W, Walk g r s W n := by
  classical
  let S := univ.filter (fun v => ∃ n W, Walk g r v W n)
  by_contra hn
  have hr : r ∈ S := mem_filter.mpr ⟨mem_univ _, _, _, Walk.stay r⟩
  have hs : s ∉ S := fun h => hn (mem_filter.mp h).2
  obtain ⟨e,he⟩ := hconn S ⟨_,hr⟩ (fun h => hs (h.symm ▸ mem_univ s))
  obtain ⟨a,b,ha,hb,had⟩ : ∃ a b, a ∈ S ∧ b ∉ S ∧ Adj g e a b := by
    rcases (mem_filter.mp he).2 with hh | hh
    · exact ⟨_,_,hh.1,hh.2,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,_,hh.1,hh.2,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨n,W,hw⟩ := (mem_filter.mp ha).2
  exact hb (mem_filter.mpr ⟨mem_univ _, _, _, hw.append (Walk.one had)⟩)

/-- The metric closure has witnesses as walks in the original multigraph. -/
theorem metric_closure (hconn : Connected g) (hc : ∀ e, 0 ≤ c e) :
    ∃ d : V → V → ℚ, Split.Metric d ∧ (∀ e, d (g.a e) (g.b e) ≤ c e) ∧
      ∀ a b, ∃ W n, Walk g a b W n ∧ cost c (counts n) = d a b := by
  classical
  have hex (a b : V) : ∃ l : ℚ,
      (∃ W n, Walk g a b W n ∧ cost c (counts n) = l) ∧
      ∀ W n, Walk g a b W n → l ≤ cost c (counts n) := by
    obtain ⟨n,⟨W,hw⟩,hm⟩ := attained c hc (fun n => ∃ W, Walk g a b W n) (reachable hconn a b)
    exact ⟨_, ⟨_, _, hw, rfl⟩, fun U k hk => hm k ⟨U,hk⟩⟩
  choose d hd hmin using hex
  have hnn (a b : V) : 0 ≤ d a b := by
    obtain ⟨_, _, _, he⟩ := hd a b
    rw [← he]
    exact sum_nonneg fun e _ => mul_nonneg (hc e) (Nat.cast_nonneg _)
  have hflip (a b : V) : d a b ≤ d b a := by
    obtain ⟨_, _, hw, he⟩ := hd b a
    obtain ⟨_, hu⟩ := backwards hw
    exact (hmin _ _ _ _ hu).trans_eq he
  refine ⟨d, ⟨hnn, ?_, fun a b => le_antisymm (hflip a b) (hflip b a), ?_⟩, ?_, hd⟩
  · intro a
    exact le_antisymm (by simpa [cost,counts] using hmin _ _ _ _ (Walk.stay a)) (hnn _ _)
  · intro a b t
    obtain ⟨_, _, hw, he⟩ := hd a b
    obtain ⟨_, _, hu, hf⟩ := hd b t
    rw [← he, ← hf, ← added]
    exact hmin _ _ _ _ (hw.append hu)
  · intro e
    have h : Adj g e (g.a e) (g.b e) := .inl ⟨rfl,rfl⟩
    simpa [single_cost] using hmin _ _ _ _ (Walk.one h)


omit [Fintype V] in
private theorem perturb (hm : Split.Metric d) {δ : ℚ} (hδ : 0 < δ) :
    ∃ d' : V → V → ℚ, Split.Metric d' ∧ (∀ u v, u ≠ v → 0 < d' u v) ∧
      ∀ u v, d u v ≤ d' u v ∧ d' u v ≤ d u v + δ := by
  let d' := fun a b => d a b + if a = b then 0 else δ
  have hb (a b : V) : d a b ≤ d' a b ∧ d' a b ≤ d a b + δ := by
    unfold d'
    split <;> constructor <;> linarith
  refine ⟨d', ⟨fun u v => (hm.nonneg _ _).trans (hb u v).1, ?_, ?_, ?_⟩, ?_, hb⟩
  · intro a
    simp [d', hm.self]
  · intro a b
    unfold d'
    by_cases h : a = b
    · subst b; rfl
    · rw [hm.symm a b, ite_eq_right h, ite_eq_right (Ne.symm h)]
  · intro a b t
    by_cases hab : a = b
    · subst b
      simp [d',hm.self]
    by_cases hbt : b = t
    · subst t
      simp [d',hm.self]
    refine (hb a t).2.trans ?_
    simp only [d',ite_eq_right hab,ite_eq_right hbt]
    linarith [hm.tri a b t]
  · intro a b hab
    unfold d'
    rw [ite_eq_right hab]
    exact add_pos_of_nonneg_of_pos (hm.nonneg _ _) hδ

variable {ε : ℚ} {q : V × V → ℚ}

/-- Transfer the metric rounding estimate to zero distances without
any loss by bounding the true minimum under every positive perturbation. -/
private theorem pseudo_round (hε : ε ≤ 1/2) (hkko : MetricRounding V ε)
    (hm : Split.Metric d) (hH : 2 < H.card) (hq : Split.Subtour H q) (hr : r ∈ H) :
    ∃ n, Walk (pairs V) r r H n ∧ cost (pairCost d) (counts n) ≤ (3/2 - ε) * Split.length d q := by
  have hα : 0 ≤ 3/2 - ε := by linarith
  have hpert (δ : ℚ) (hδ : 0 < δ) :
      ∃ n, Walk (pairs V) r r H n ∧ cost (pairCost d) (counts n) ≤
        (3/2 - ε) * (Split.length d q + (∑ e, q e) * δ) := by
    obtain ⟨d', hm', hp, hb⟩ := perturb hm hδ
    obtain ⟨n, hw, hcost⟩ := hkko d' hm' hp H q hH hq r hr
    refine ⟨n, hw, le_trans ?_ (hcost.trans (mul_le_mul_of_nonneg_left ?_ hα))⟩
    · exact sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_right (hb e.1 e.2).1 (Nat.cast_nonneg _)
    · unfold Split.length
      rw [sum_mul, ← sum_add_distrib]
      refine sum_le_sum ?_
      intro e _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hb e.1 e.2).2 (hq.nn e)
  obtain ⟨n, hn, _⟩ := hpert 1 one_pos
  obtain ⟨m, hm', hbest⟩ := attained (pairCost d) (fun e => hm.nonneg _ _)
    (Walk (pairs V) r r H) ⟨n, hn⟩
  refine ⟨m, hm', ?_⟩
  by_contra! hgap
  let gap := cost (pairCost d) (counts m) - (3/2 - ε) * Split.length d q
  let factor := (3/2 - ε) * (∑ e, q e) + 1
  have hf : 0 < factor := add_pos_of_nonneg_of_pos
    (mul_nonneg hα (sum_nonneg fun e _ => hq.nn e)) one_pos
  have hδ : 0 < gap / factor := div_pos (sub_pos.mpr hgap) hf
  obtain ⟨k, hw, hk⟩ := hpert _ hδ
  have heq : factor * (gap / factor) = gap := mul_div_cancel₀ _ (ne_of_gt hf)
  have heq' : ((3/2 - ε) * (∑ e, q e) + 1) * (gap / factor) =
      cost (pairCost d) (counts m) - (3/2 - ε) * Split.length d q := heq
  linarith only [heq', hδ, (hbest k hw).trans hk]

/-- With two cities every subtour solution costs exactly twice their
distance. A double crossing attains this value. -/
private theorem two_cities (hε : ε ≤ 1/2) (hm : Split.Metric d)
    (hH : H.card = 2) (hq : Split.Subtour H q) (hr : r ∈ H) :
    ∃ n, Walk (pairs V) r r H n ∧ cost (pairCost d) (counts n) ≤ (3/2 - ε) * Split.length d q := by
  obtain ⟨s,hs,hsr⟩ : ∃ s ∈ H, s ≠ r := by
    obtain ⟨a,b,ha,hb,hne⟩ := one_lt_card_iff.mp (show 1 < H.card by omega)
    by_cases har : a = r
    · exact ⟨b,hb,fun h => hne (har.trans h.symm)⟩
    exact ⟨a,ha,har⟩
  have he : H = {r,s} := by
    exact (eq_of_subset_of_card_le (insert_subset hr (singleton_subset_iff.mpr hs))
      (by simp [hH, Ne.symm hsr])).symm
  have hlen : Split.length d q = 2 * d r s := by
    rw [← hq.degree r hr, Split.cap, sum_mul]
    refine sum_congr rfl ?_
    rintro ⟨a,b⟩ _
    rcases (hq.nn (a,b)).eq_or_lt with hz | hp
    · simp [← hz]
    obtain ⟨ha,hb,hne⟩ := hq.supp a b hp
    rw [he, mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst a <;> subst b
    · exact (hne rfl).elim
    · simp [Split.sep, hsr]
    · simp [Split.sep, hsr, hm.symm s r]
    · exact (hne rfl).elim
  let e := (r,s)
  have had : Adj (pairs V) e r s := .inl ⟨rfl,rfl⟩
  refine ⟨unitEdge e + unitEdge e, ?_, ?_⟩
  · have hw := (Walk.one had).append (Walk.one (show Adj (pairs V) e s r from had.symm))
    rw [he]
    simpa [pair_comm s r] using hw
  · rw [added, single_cost, hlen]
    change d r s + d r s ≤ _
    have h := mul_le_mul_of_nonneg_right (show (1 : ℚ) ≤ 3/2 - ε by linarith)
      (mul_nonneg (show (0:ℚ) ≤ 2 by norm_num) (hm.nonneg r s))
    linarith

/-- Replace each used metric label by its shortest walk. -/
private theorem expand_walk (hm : Split.Metric d)
    (hd : ∀ a b, ∃ W n, Walk g a b W n ∧ cost c (counts n) = d a b)
    {m : V × V → ℕ} (hw : Walk (pairs V) r s H m) :
    ∃ W n, Walk g r s W n ∧ H ⊆ W ∧ cost c (counts n) = cost (pairCost d) (counts m) := by
  induction hw with
  | stay v => exact ⟨_,_,Walk.stay v,Subset.refl _,by simp [cost,counts]⟩
  | @step v u w e D k h _ ih =>
    obtain ⟨W,n,hw,hs,he⟩ := ih
    obtain ⟨U,l,hu,hl⟩ := hd v u
    refine ⟨_,_,hu.append hw,
      insert_subset (mem_union_left _ hu.start) (hs.trans subset_union_right),?_⟩
    rw [added, added, single_cost, he, hl]
    congr 1
    exact (Split.incident_eq hm.symm (show Split.incident v u e from
      h.imp (fun h => Prod.ext h.1 h.2) (fun h => Prod.ext h.1 h.2))).symm

/-- From finite metric TSP rounding to all terminal-cut instances on the
original connected graph. -/
theorem route_of_metric (hconn : Connected g) (hc : ∀ e, 0 ≤ c e)
    (hε : ε ≤ 1/2) (hkko : MetricRounding V ε) (r : V) : Route g r c ε := by
  intro H z hr hz ht
  by_cases hH : 1 < H.card
  · obtain ⟨d, hm, hdc, hd⟩ := metric_closure hconn hc
    obtain ⟨q, hq, hlen⟩ := Split.metric_reduction hm hdc hz ht hH
    have hex : ∃ n, Walk (pairs V) r r H n ∧
        cost (pairCost d) (counts n) ≤ (3/2 - ε) * Split.length d q := by
      by_cases h2 : 2 < H.card
      · exact pseudo_round hε hkko hm h2 hq hr
      exact two_cities hε hm (by omega) hq hr
    obtain ⟨n,hn,hn'⟩ := hex
    obtain ⟨W,k,hw,hs,he⟩ := expand_walk hm hd hn
    exact ⟨W,k,hw,hs,he.trans_le (hn'.trans (mul_le_mul_of_nonneg_left hlen (by linarith)))⟩
  have hsub : H = {r} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hr) (by simp; omega)).symm
  refine ⟨_,_,Walk.stay r,by rw [hsub],?_⟩
  have h0 : 0 ≤ cost c z := sum_nonneg fun e _ => mul_nonneg (hc e) (hz e)
  simpa [counts,cost] using mul_nonneg (show 0 ≤ 3/2 - ε by linarith) h0

end PCTSP.Model

