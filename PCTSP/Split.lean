module

public import PCTSP.Transfer
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Parsimony for uniform terminal requirements

An elementary splitting proof of the metric step of the strict transfer.
Arcs are labels of undirected edges; the two orientations may both carry
weight. We will not need compactness, rational denominator bounds, or a
splitting theorem. For each vertex, first minimize the number of slack
terminal cuts and then the number of positive incident edges.
-/
namespace PCTSP.Split
open Finset

variable {V : Type} [DecidableEq V]

/-- Metric closure, allowing distinct points at distance zero. -/
structure Metric (d : V → V → ℚ) : Prop where
  nonneg : ∀ a b, 0 ≤ d a b
  self : ∀ a, d a a = 0
  symm : ∀ a b, d a b = d b a
  tri : ∀ a b c, d a c ≤ d a b + d b c

def separates (H S : Finset V) : Prop :=
  (∃ i ∈ H, i ∈ S) ∧ (∃ j ∈ H, j ∉ S)

def sep (S : Finset V) (a b : V) : ℚ :=
  if a ∈ S then if b ∈ S then 0 else 1 else if b ∈ S then 1 else 0

lemma sep_comm (S : Finset V) (a b : V) : sep S a b = sep S b a := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [sep, ha, hb]

lemma sep_nonneg (S : Finset V) (a b : V) : 0 ≤ sep S a b := by
  unfold sep
  split_ifs <;> norm_num

def incident (s u : V) (e : V × V) : Prop :=
  e = (s,u) ∨ e = (u,s)

omit [DecidableEq V] in
lemma incident_eq {s u : V} {e : V × V} {d : V → V → ℚ}
    (sym : ∀ a b, d a b = d b a) (he : incident s u e) : d e.1 e.2 = d s u := by
  rcases he with rfl | rfl
  · rfl
  · exact sym _ _

def neighbor (q : V × V → ℚ) (s u : V) : Prop :=
  u ≠ s ∧ ∃ e, incident s u e ∧ 0 < q e

variable [Fintype V]

def cap (q : V × V → ℚ) (S : Finset V) : ℚ := ∑ e, q e * sep S e.1 e.2

structure Feasible (H : Finset V) (q : V × V → ℚ) : Prop where
  nn : ∀ e, 0 ≤ q e
  cuts : ∀ S, separates H S → 2 ≤ cap q S

def length (d : V → V → ℚ) (q : V × V → ℚ) : ℚ := ∑ e, q e * d e.1 e.2

def tight (H : Finset V) (q : V × V → ℚ) (s : V) (S : Finset V) : Prop :=
  s ∉ S ∧ separates H S ∧ cap q S = 2

def blocked (H : Finset V) (q : V × V → ℚ) (s u v : V) : Prop :=
  ∃ S, tight H q s S ∧ u ∈ S ∧ v ∈ S

variable {q : V × V → ℚ} {H S T : Finset V} {s u v : V}

lemma cap_nonneg (hn : ∀ e, 0 ≤ q e) (S : Finset V) : 0 ≤ cap q S :=
  sum_nonneg fun e _ => mul_nonneg (hn e) (sep_nonneg _ _ _)

lemma cap_compl (q : V × V → ℚ) (S : Finset V) : cap q Sᶜ = cap q S := by
  apply sum_congr rfl
  intro e _
  by_cases ha : e.1 ∈ S <;> by_cases hb : e.2 ∈ S <;> simp [sep, ha, hb]

omit [Fintype V] in
lemma sep_submod (S T : Finset V) (a b : V) :
    sep (S ∩ T) a b + sep (S ∪ T) a b ≤ sep S a b + sep T a b := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    by_cases hc : a ∈ T <;> by_cases hd : b ∈ T <;> norm_num [sep, ha, hb, hc, hd]

lemma submod (hn : ∀ e, 0 ≤ q e) (S T : Finset V) :
    cap q (S ∩ T) + cap q (S ∪ T) ≤ cap q S + cap q T := by
  unfold cap
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sep_submod _ _ _ _) (hn e)

lemma strict_diff (hn : ∀ e, 0 ≤ q e) (hu : neighbor q s u)
    (hs : s ∉ S) (ht : s ∉ T) (huS : u ∈ S) (huT : u ∈ T) :
    cap q (S \ T) + cap q (T \ S) < cap q S + cap q T := by
  obtain ⟨_, e, hinc, he⟩ := hu
  have hid : S \ T = S ∩ Tᶜ := by ext; simp
  have hid' : T \ S = (S ∪ Tᶜ)ᶜ := by ext; simp [and_comm]
  rw [hid, hid', cap_compl, ← cap_compl q T]
  unfold cap
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_lt_sum
  · intro f _
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (sep_submod _ _ _ _) (hn f)
  · refine ⟨e, mem_univ _, ?_⟩
    rw [← mul_add, ← mul_add]
    apply mul_lt_mul_of_pos_left _ he
    rcases hinc with rfl | rfl <;> norm_num [sep, hs, ht, huS, huT]

omit [Fintype V] in
lemma uncross (hS : separates H S) (hT : separates H T) :
    (separates H (S ∩ T) ∧ separates H (S ∪ T)) ∨
    (separates H (S \ T) ∧ separates H (T \ S)) := by
  obtain ⟨⟨a, ha, haS⟩, ⟨b, hb, hbS⟩⟩ := hS
  obtain ⟨⟨c, hc, hcT⟩, ⟨d, hd, hdT⟩⟩ := hT
  by_cases hi : ∃ i ∈ H, i ∈ S ∩ T
  · by_cases hj : ∃ j ∈ H, j ∉ S ∪ T
    · exact .inl ⟨⟨hi, b, hb, fun h => hbS (mem_inter.mp h).1⟩,
        ⟨⟨a, ha, mem_union_left _ haS⟩, hj⟩⟩
    · have hdS : d ∈ S := by
        by_contra h
        exact hj ⟨d, hd, by simp [h, hdT]⟩
      have hbT : b ∈ T := by
        by_contra h
        exact hj ⟨b, hb, by simp [h, hbS]⟩
      exact .inr ⟨⟨⟨d, hd, mem_sdiff.mpr ⟨hdS, hdT⟩⟩, b, hb, by simp [hbS]⟩,
        ⟨⟨b, hb, mem_sdiff.mpr ⟨hbT, hbS⟩⟩, d, hd, by simp [hdT]⟩⟩
  · have haT : a ∉ T := fun h => hi ⟨a, ha, mem_inter.mpr ⟨haS, h⟩⟩
    have hcS : c ∉ S := fun h => hi ⟨c, hc, mem_inter.mpr ⟨h, hcT⟩⟩
    exact .inr ⟨⟨⟨a, ha, mem_sdiff.mpr ⟨haS, haT⟩⟩, b, hb, by simp [hbS]⟩,
      ⟨⟨c, hc, mem_sdiff.mpr ⟨hcT, hcS⟩⟩, d, hd, by simp [hdT]⟩⟩

lemma tight_union (hf : Feasible H q) (hu : neighbor q s u)
    (hS : tight H q s S) (hT : tight H q s T) (huS : u ∈ S) (huT : u ∈ T) :
    tight H q s (S ∪ T) := by
  obtain ⟨hs, hsep, hcap⟩ := hS
  obtain ⟨ht, htsep, htcap⟩ := hT
  rcases uncross hsep htsep with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · refine ⟨by simp [hs, ht], hj, ?_⟩
    linarith [hf.cuts _ hi, hf.cuts _ hj, submod hf.nn S T]
  · exfalso
    linarith [hf.cuts _ hi, hf.cuts _ hj, strict_diff hf.nn hu hs ht huS huT]


lemma degree_cover (hn : ∀ e, 0 ≤ q e) (hs : s ∉ S)
    (h : ∀ u, neighbor q s u → u ∈ S) :
    cap q S = cap q (insert s S) + cap q {s} := by
  unfold cap
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases hp : 0 < q (a,b)
  · by_cases ha : a = s
    · subst a
      by_cases hb : b = s
      · subst b; simp [sep, hs]
      · have hbS := h b ⟨hb, (s,b), Or.inl rfl, hp⟩
        simp [sep, hs, hbS, hb]
    · by_cases hb : b = s
      · subst b
        have haS := h a ⟨ha, (a,s), Or.inr rfl, hp⟩
        simp [sep, hs, haS, ha]
      · simp [sep, ha, hb]
  · have hz := le_antisymm (not_lt.mp hp) (hn _)
    simp [hz]

def quota (H : Finset V) (s : V) : ℚ := if s ∈ H then 2 else 0

lemma not_cover (hf : Feasible H q) (hs : quota H s < cap q {s})
    (ht : tight H q s S) (h : ∀ u, neighbor q s u → u ∈ S) : False := by
  obtain ⟨hsS, hsep, hcap⟩ := ht
  have heq := degree_cover hf.nn hsS h
  by_cases hsH : s ∈ H
  · rw [quota, ite_eq_left hsH] at hs
    linarith [cap_nonneg hf.nn (insert s S)]
  · rw [quota, ite_eq_right hsH] at hs
    obtain ⟨⟨a, ha, haS⟩, ⟨b, hb, hbS⟩⟩ := hsep
    have hbs : b ≠ s := fun hbs => hsH (hbs ▸ hb)
    have hnew : separates H (insert s S) :=
      ⟨⟨a, ha, mem_insert_of_mem haS⟩, b, hb, by simp [hbs, hbS]⟩
    linarith [hf.cuts _ hnew]

/-- A maximal blocking set must miss a positive neighbor. -/
lemma admissible (hf : Feasible H q) (hs : quota H s < cap q {s}) :
    ∃ u v, neighbor q s u ∧ neighbor q s v ∧ ¬ blocked H q s u v := by
  classical
  have hu : ∃ u, neighbor q s u := by
    by_contra h
    have he := degree_cover hf.nn (by simp : s ∉ (∅ : Finset V)) (fun u hu => (h ⟨u,hu⟩).elim)
    have h0 : cap q ∅ = 0 := by simp [cap, sep]
    have hn : 0 ≤ quota H s := by unfold quota; split <;> norm_num
    linarith [cap_nonneg hf.nn (insert s ∅)]
  obtain ⟨u, hu⟩ := hu
  by_cases h : blocked H q s u u
  · let F := univ.filter fun A => tight H q s A ∧ u ∈ A
    have hF : F.Nonempty := by
      obtain ⟨S, ht, huS, _⟩ := h
      exact ⟨S, mem_filter.mpr ⟨mem_univ _, ht, huS⟩⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image F card hF
    obtain ⟨ht, huS⟩ := (mem_filter.mp hS).2
    have hmiss : ∃ v, neighbor q s v ∧ v ∉ S := by
      apply Classical.byContradiction
      intro hmiss
      apply not_cover hf hs ht
      intro v hv
      by_contra h
      exact hmiss ⟨v,hv,h⟩
    obtain ⟨v,hv,hvS⟩ := hmiss
    refine ⟨u,v,hu,hv,?_⟩
    rintro ⟨T, htT, huT, hvT⟩
    have hmem : S ∪ T ∈ F := mem_filter.mpr
      ⟨mem_univ _, tight_union hf hu ht htT huS huT, mem_union_left _ huS⟩
    have hsub : S ⊂ S ∪ T :=
      ⟨subset_union_left, fun hsub => hvS (hsub (mem_union_right _ hvT))⟩
    exact (not_lt_of_ge (hmax _ hmem)) (card_lt_card hsub)
  · exact ⟨u,u,hu,hu,h⟩

/-- Only cuts separating the splitting vertex from both new endpoints shrink. -/
def shrinks (S : Finset V) (s u v : V) : Prop :=
  (s ∉ S ∧ u ∈ S ∧ v ∈ S) ∨ (s ∈ S ∧ u ∉ S ∧ v ∉ S)

instance (S : Finset V) (s u v : V) : Decidable (shrinks S s u v) := by
  unfold shrinks; infer_instance

omit [Fintype V] in
lemma sep_split (S : Finset V) (s u v : V) :
    sep S s u + sep S s v - sep S u v = if shrinks S s u v then (2 : ℚ) else 0 := by
  by_cases hs : s ∈ S <;> by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    norm_num [sep, shrinks, hs, hu, hv]

lemma slack (hf : Feasible H q) (ha : ¬ blocked H q s u v)
    (hs : separates H S) (hc : shrinks S s u v) : 2 < cap q S := by
  apply lt_of_le_of_ne (hf.cuts S hs)
  intro h
  apply ha
  rcases hc with ⟨hsS, hu, hv⟩ | ⟨hsS, hu, hv⟩
  · exact ⟨S, ⟨hsS, hs, h.symm⟩, hu, hv⟩
  · obtain ⟨⟨a, ha, haS⟩, ⟨b, hb, hbS⟩⟩ := hs
    refine ⟨Sᶜ, ⟨by simpa using hsS, ?_, by rw [cap_compl, h]⟩,
      mem_compl.mpr hu, mem_compl.mpr hv⟩
    exact ⟨⟨b, hb, mem_compl.mpr hbS⟩, a, ha, by simpa using haS⟩


/-- A split may use the same old edge twice. In that case half its
weight is the relevant upper bound and the new arc is a loop. -/
def splitAt (q : V × V → ℚ) (u v : V) (e f : V × V) (δ : ℚ) (t : V × V) : ℚ :=
  q t - (if t = e then δ else 0) - (if t = f then δ else 0) +
    (if t = (u,v) then δ else 0)

def bound (q : V × V → ℚ) (e f : V × V) : ℚ :=
  if e = f then q e / 2 else min (q e) (q f)

variable {e f : V × V} {δ : ℚ} {d : V → V → ℚ}

omit [Fintype V] in
lemma bound_pos (he : 0 < q e) (hf : 0 < q f) : 0 < bound q e f := by
  unfold bound
  split
  · positivity
  · exact lt_min he hf

omit [Fintype V] in
lemma split_nn (hn : ∀ t, 0 ≤ q t) (hδ : 0 < δ) (hb : δ ≤ bound q e f) (t : V × V) :
    0 ≤ splitAt q u v e f δ t := by
  unfold splitAt
  apply add_nonneg
  · by_cases hef : e = f
    · subst f
      simp only [bound, ite_true] at hb
      by_cases h : t = e
      · subst t
        simp
        linarith
      · simpa [h] using hn t
    · simp [bound, hef] at hb
      by_cases h : t = e
      · subst t; simpa [hef] using hb.1
      · by_cases hf : t = f
        · subst t; simpa [h] using hb.2
        · simpa [h, hf] using hn t
  · split <;> linarith

lemma split_sum (sq : ∀ a b, d a b = d b a)
    (he : incident s u e) (hf : incident s v f) (δ : ℚ) (q : V × V → ℚ) :
    length d (splitAt q u v e f δ) =
      length d q - δ * (d s u + d s v - d u v) := by
  unfold length splitAt
  simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true, incident_eq sq he, incident_eq sq hf]
  ring

lemma split_length (hm : Metric d) (he : incident s u e) (hf : incident s v f)
    (hδ : 0 < δ) : length d (splitAt q u v e f δ) ≤ length d q := by
  rw [split_sum hm.symm he hf]
  apply sub_le_self
  apply mul_nonneg hδ.le
  exact sub_nonneg.mpr (by rw [hm.symm s u]; exact hm.tri _ _ _)

lemma split_cap (he : incident s u e) (hf : incident s v f) (S : Finset V) :
    cap (splitAt q u v e f δ) S = cap q S - δ * (if shrinks S s u v then 2 else 0) := by
  rw [← sep_split]
  exact split_sum (sep_comm S) he hf δ q

lemma split_cap_le (he : incident s u e) (hf : incident s v f)
    (hδ : 0 < δ) (S : Finset V) : cap (splitAt q u v e f δ) S ≤ cap q S := by
  rw [split_cap he hf]
  apply sub_le_self
  apply mul_nonneg hδ.le
  split <;> norm_num

omit [Fintype V] in
lemma take_step {A : Type} [Fintype A] (p : A → Prop) (w : A → ℚ) (b : ℚ)
    (hb : 0 < b) (hw : ∀ i, p i → 0 < w i) :
    ∃ δ, 0 < δ ∧ δ ≤ b ∧ (∀ i, p i → δ ≤ w i) ∧ (δ = b ∨ ∃ i, p i ∧ δ = w i) := by
  classical
  let F := insert b ((univ.filter p).image w)
  have hF : F.Nonempty := ⟨b, mem_insert_self _ _⟩
  let δ := F.min' hF
  have hh : δ = b ∨ ∃ i, p i ∧ δ = w i := by
    have h : δ ∈ F := min'_mem F hF
    simpa [F, eq_comm] using h
  refine ⟨δ, ?_, min'_le F b (mem_insert_self _ _), ?_, hh⟩
  · rcases hh with h | ⟨i,hi,h⟩
    · exact h.symm ▸ hb
    · rw [h]; exact hw i hi
  · intro i hi
    exact min'_le F _ (mem_insert_of_mem (mem_image_of_mem w
      (mem_filter.mpr ⟨mem_univ _, hi⟩)))

def star (s : V) (q : V × V → ℚ) : Finset (V × V) :=
  univ.filter fun t => (t.1 = s ∨ t.2 = s) ∧ 0 < q t

lemma star_decrease (hu : u ≠ s) (hv : v ≠ s) (he : incident s u e) (hf : incident s v f)
    (hqe : 0 < q e) (hqf : 0 < q f) :
    star s (splitAt q u v e f (bound q e f)) ⊂ star s q := by
  have hne (t : V × V) (h : t.1 = s ∨ t.2 = s) : t ≠ (u,v) := by
    rintro rfl
    exact h.elim hu hv
  have ie : e.1 = s ∨ e.2 = s := by rcases he with rfl | rfl <;> simp
  have jf : f.1 = s ∨ f.2 = s := by rcases hf with rfl | rfl <;> simp
  constructor
  · intro t h
    obtain ⟨_, ht, hq⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_univ _, ht, ?_⟩
    have hb := bound_pos hqe hqf
    rw [splitAt, ite_eq_right (hne t ht)] at hq
    split_ifs at hq <;> linarith
  · intro h
    have h1 := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ e, ie, hqe⟩))).2.2
    have h2 := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ f, jf, hqf⟩))).2.2
    rw [splitAt, ite_eq_right (hne e ie)] at h1
    rw [splitAt, ite_eq_right (hne f jf)] at h2
    by_cases h : e = f
    · subst f
      simp [bound] at h1
      linarith
    · simp [bound, h, Ne.symm h] at h1 h2
      exact lt_asymm h1 h2

/-- Slack terminal cuts. There are finitely many of them even though
the set of rational vectors over which we optimize is infinite. -/
noncomputable def loose (H : Finset V) (q : V × V → ℚ) : Finset (Finset V) := by
  classical
  exact univ.filter fun S => separates H S ∧ 2 < cap q S

lemma mem_loose : S ∈ loose H q ↔ separates H S ∧ 2 < cap q S := by
  classical
  simp [loose]

/-- Comparison to a reference vector, preserving feasibility and only
decreasing the total cost and the capacity of every cut. -/
structure Reduced (H : Finset V) (d : V → V → ℚ) (q z : V × V → ℚ) : Prop
    extends Feasible H z where
  len : length d z ≤ length d q
  cuts_le : ∀ S, cap z S ≤ cap q S

variable {z w : V × V → ℚ}

lemma reduced_refl (hf : Feasible H q) (d : V → V → ℚ) : Reduced H d q q :=
  ⟨hf, le_rfl, fun _ => le_rfl⟩

lemma Reduced.trans (hz : Reduced H d q z) (hw : Reduced H d z w) :
    Reduced H d q w :=
  ⟨hw.toFeasible, hw.len.trans hz.len, fun S => (hw.cuts_le S).trans (hz.cuts_le S)⟩

lemma Reduced.subset (hz : Reduced H d q z) : loose H z ⊆ loose H q := by
  intro S h
  obtain ⟨hs, hc⟩ := mem_loose.mp h
  exact mem_loose.mpr ⟨hs, hc.trans_le (hz.cuts_le S)⟩

/-- If a quota is exceeded, a split tightens a new cut or loses an
incident edge. No previously tight cut gains slack. -/
lemma improve (hf : Feasible H q) (hm : Metric d) (hs : quota H s < cap q {s}) :
    ∃ z, Reduced H d q z ∧ (loose H z ⊂ loose H q ∨ star s z ⊂ star s q) := by
  classical
  obtain ⟨u,v,⟨hu,e,he,hqe⟩,⟨hv,f,hf',hqf⟩,ha⟩ := admissible hf hs
  obtain ⟨δ, hδ, hb, hw, hhit⟩ := take_step
    (fun S => separates H S ∧ shrinks S s u v) (fun S => (cap q S - 2)/2)
    (bound q e f) (bound_pos hqe hqf)
    (fun _ h => div_pos (sub_pos.mpr (slack hf ha h.1 h.2)) (by norm_num))
  let z := splitAt q u v e f δ
  have hr : Reduced H d q z := by
    refine ⟨⟨split_nn hf.nn hδ hb, ?_⟩, split_length hm he hf' hδ, split_cap_le he hf' hδ⟩
    intro S hS
    unfold z
    rw [split_cap he hf']
    by_cases hsh : shrinks S s u v
    · rw [ite_eq_left hsh]
      linarith [hw S ⟨hS, hsh⟩]
    · rw [ite_eq_right hsh, mul_zero, sub_zero]
      exact hf.cuts S hS
  refine ⟨z, hr, ?_⟩
  rcases hhit with hhit | ⟨S, ⟨hs, hc⟩, hhit⟩
  · right
    unfold z
    rw [hhit]
    exact star_decrease hu hv he hf' hqe hqf
  · left
    refine ⟨hr.subset, ?_⟩
    intro hsub
    have hc' := (mem_loose.mp (hsub (mem_loose.mpr ⟨hs, slack hf ha hs hc⟩))).2
    unfold z at hc'
    rw [split_cap he hf', ite_eq_left hc] at hc'
    linarith

lemma minimize {A : Type} (P : A → Prop) (hP : ∃ a, P a) (f : A → ℕ) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have h : ∃ n, ∃ a, P a ∧ f a = n := by
    obtain ⟨a,ha⟩ := hP
    exact ⟨f a,a,ha,rfl⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec h
  refine ⟨a, ha, ?_⟩
  intro b hb
  rw [he]
  exact Nat.find_min' h ⟨b,hb,rfl⟩

lemma fix_vertex (hf : Feasible H q) (hm : Metric d) (s : V) :
    ∃ z, Reduced H d q z ∧ cap z {s} ≤ quota H s := by
  obtain ⟨z,hz,hmin⟩ := minimize (Reduced H d q) ⟨q,reduced_refl hf d⟩
    (fun w => (loose H w).card)
  obtain ⟨w,⟨hw,hc⟩,hstar⟩ := minimize
    (fun w => Reduced H d q w ∧ (loose H w).card ≤ (loose H z).card)
    ⟨z,hz,le_rfl⟩ (fun w => (star s w).card)
  refine ⟨w, hw, ?_⟩
  by_contra h
  obtain ⟨p,hp,hlt⟩ := improve hw.toFeasible hm (not_le.mp h)
  have he := hw.trans hp
  rcases hlt with hlt | hlt
  · exact (not_lt_of_ge (hmin p he)) ((card_lt_card hlt).trans_le hc)
  · exact (not_lt_of_ge (hstar p ⟨he, (card_le_card hp.subset).trans hc⟩)) (card_lt_card hlt)

lemma fix_all (hf : Feasible H q) (hm : Metric d) (U : Finset V) :
    ∃ z, Reduced H d q z ∧ ∀ s ∈ U, cap z {s} ≤ quota H s := by
  induction U using Finset.induction_on with
  | empty => exact ⟨q, reduced_refl hf d, by simp⟩
  | @insert s U _ ih =>
    obtain ⟨z,hz,hu⟩ := ih
    obtain ⟨w,hw,hs⟩ := fix_vertex hz.toFeasible hm s
    refine ⟨w, hz.trans hw, ?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hs
    · exact (hw.cuts_le _).trans (hu t ht)


/-- A subtour LP vector with zero padding outside the terminal pairs.
The two labels (u,v) and (v,u) represent parallel undirected edges. -/
structure Subtour (H : Finset V) (q : V × V → ℚ) : Prop extends Feasible H q where
  supp : ∀ a b, 0 < q (a,b) → a ∈ H ∧ b ∈ H ∧ a ≠ b
  degree : ∀ s ∈ H, cap q {s} = 2

def eraseLoops (q : V × V → ℚ) (e : V × V) : ℚ := if e.1 = e.2 then 0 else q e

lemma erase_cap (q : V × V → ℚ) (S : Finset V) : cap (eraseLoops q) S = cap q S := by
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases h : a = b
  · subst b; by_cases ha : a ∈ S <;> simp [sep, ha, eraseLoops]
  · simp [eraseLoops,h]

lemma erase_cost (q : V × V → ℚ) (hm : Metric d) : length d (eraseLoops q) = length d q := by
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases h : a = b
  · subst b; simp [hm.self]
  · simp [eraseLoops,h]

lemma restricted (hf : Feasible H q) (hb : ∀ s, cap q {s} ≤ quota H s)
    (hH : 1 < H.card) : Subtour H (eraseLoops q) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro e; unfold eraseLoops; split
    · exact le_rfl
    · exact hf.nn _
  · intro S hs; rw [erase_cap]; exact hf.cuts S hs
  · intro a b he
    have hab : a ≠ b := by rintro rfl; simp [eraseLoops] at he
    simp [eraseLoops,hab] at he
    have claim (s : V) (h : sep {s} a b = 1) : s ∈ H := by
      by_contra hn
      have ht := hb s
      rw [quota, ite_eq_right hn] at ht
      have hm : q (a,b) * sep {s} a b ≤ cap q {s} :=
        single_le_sum (f := fun e => q e * sep {s} e.1 e.2)
          (fun e _ => mul_nonneg (hf.nn e) (sep_nonneg _ _ _)) (mem_univ (a,b))
      rw [h, mul_one] at hm
      linarith
    exact ⟨claim a (by simp [sep, Ne.symm hab]), claim b (by simp [sep, hab]), hab⟩
  · intro s hs
    have hsep : separates H {s} := by
      obtain ⟨a,b,ha,hb,hne⟩ := one_lt_card_iff.mp hH
      refine ⟨⟨s,hs,mem_singleton_self _⟩,?_⟩
      by_cases h : a = s
      · subst s; exact ⟨b,hb,by simp [Ne.symm hne]⟩
      · exact ⟨a,ha,by simp [h]⟩
    rw [erase_cap]
    exact le_antisymm (by simpa [quota,hs] using hb s) (hf.cuts _ hsep)

theorem parsimony (hf : Feasible H q) (hm : Metric d) (hH : 1 < H.card) :
    ∃ z, Subtour H z ∧ length d z ≤ length d q := by
  obtain ⟨w, hw, hu⟩ := fix_all hf hm univ
  exact ⟨eraseLoops w, restricted hw.toFeasible (fun s => hu s (mem_univ _)) hH,
    (erase_cost _ hm).le.trans hw.len⟩

variable {E : Type} [Fintype E] {g : Graph V E} {x c : E → ℚ}

/-- Aggregate parallel edges in their given orientation. -/
def aggregate (g : Graph V E) (x : E → ℚ) (t : V × V) : ℚ :=
  ∑ e, if (g.a e, g.b e) = t then x e else 0

lemma aggregate_sum (g : Graph V E) (x : E → ℚ) (d : V → V → ℚ) :
    length d (aggregate g x) = ∑ e, x e * d (g.a e) (g.b e) := by
  unfold length aggregate
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [ite_mul]

lemma aggregate_cap (g : Graph V E) (x : E → ℚ) (S : Finset V) :
    cap (aggregate g x) S = mass x (g.cut S) := by
  change length (sep S) (aggregate g x) = _
  rw [aggregate_sum, mass, Graph.cut, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases ha : g.a e ∈ S <;> by_cases hb : g.b e ∈ S <;> simp [sep, ha, hb]

/-- Terminal-only subtour relaxation directly from the cut vector on
the original graph. The pseudometric may in particular be shortest-path
distances; no positivity assumption on pairwise distances is required. -/
theorem metric_reduction (hm : Metric d) (hc : ∀ e, d (g.a e) (g.b e) ≤ c e)
    (hx : ∀ e, 0 ≤ x e) (ht : Transfer.TerminalCuts g H x) (hH : 1 < H.card) :
    ∃ z, Subtour H z ∧ length d z ≤ cost c x := by
  have hf : Feasible H (aggregate g x) := by
    constructor
    · intro t
      apply sum_nonneg
      intro e _
      split
      · exact hx e
      · exact le_rfl
    · rintro S ⟨⟨v,hv,hvS⟩,⟨w,hw,hwS⟩⟩
      rw [aggregate_cap]
      exact ht S v w hv hw hvS hwS
  obtain ⟨z,hz,hcost⟩ := parsimony hf hm hH
  refine ⟨z,hz,hcost.trans ?_⟩
  rw [aggregate_sum]
  apply sum_le_sum
  intro e _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hc e) (hx e)

end PCTSP.Split
