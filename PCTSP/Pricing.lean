module

public import PCTSP.Basic

@[expose] public section

/-!
A finite pricing theorem for discounted passage counts.

The hypotheses describe single lifts and two-way switches. They contain no chosen
prices, lower bounds, or optimization oracles. We keep the original outcome type
throughout: a contracted cut and all its descendants are marked as restricted.
All sums of counts are taken before applying the convex discount.
-/

namespace PCTSP.Pricing

open Finset

variable {I J : Type}

def waived (k : I → J → ℕ) (R : Finset I) (x : J) : Prop :=
  ∀ i ∈ R, k i x ≤ 1

def closed (sub : I → Finset I) (S : Finset I) : Prop :=
  ∀ i ∈ S, sub i ⊆ S

/-- An outcome with one passage can be rerouted within the region to have
at most one passage through every descendant. In a multiple passage switch,
one output is rerouted this way, the other loses one passage. -/
structure Exchange (U : Finset I) (k : I → J → ℕ) (ell : J → ℚ) where
  sub : I → Finset I
  base : closed sub U
  self : ∀ i ∈ U, i ∈ sub i
  nested : ∀ i ∈ U, closed sub (sub i)
  smaller : ∀ i ∈ U, ∀ b ∈ sub i, b ≠ i → (sub b).card < (sub i).card
  laminar : ∀ i ∈ U, ∀ a ∈ U, ∀ b ∈ sub i, b ∈ sub a → i ∈ sub a ∨ a ∈ sub i
  repair : ∀ i ∈ U, ∀ R ⊆ U, closed sub R → Disjoint R (sub i) →
    ∀ x, waived k R x → k i x = 1 →
    ∃ z, waived k R z ∧ waived k (sub i) z ∧ ell z ≤ ell x ∧
      ∀ a ∈ U, a ∉ R → a ∉ sub i → k a z ≤ k a x
  switch : ∀ i ∈ U, ∀ R ⊆ U, closed sub R → Disjoint R (sub i) →
    ∀ x b, waived k R x → waived k R b → 2 ≤ k i x → k i b = 0 →
    ∃ z y, waived k R z ∧ waived k (sub i) z ∧ waived k R y ∧
      k i y + 1 = k i x ∧ ell z + ell y ≤ ell x + ell b ∧
      ∀ a ∈ U, a ∉ R → a ∉ sub i → k a z + k a y ≤ k a x + k a b

def disc (k : I → J → ℕ) (cap : I → ℚ) (S : Finset I) (x : J) : ℚ :=
  ∑ i ∈ S, cap i * max ((k i x : ℚ) - 1) 0

def lin (k : I → J → ℕ) (p : I → ℚ) (S : Finset I) (x : J) : ℚ :=
  ∑ i ∈ S, p i * ((k i x : ℚ) - 1)

def box (S : Finset I) (cap p : I → ℚ) : Prop :=
  ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ cap i

variable {U S R P : Finset I} {k : I → J → ℕ} {ell : J → ℚ}
  {p q cap : I → ℚ}

theorem slope_bound {s c a : ℚ} (hs : 0 ≤ s) (hsc : s ≤ c) :
    s * a ≤ c * max a 0 :=
  (mul_le_mul_of_nonneg_left (le_max_left a 0) hs).trans
    (mul_le_mul_of_nonneg_right hsc (le_max_right a 0))

theorem weak (k : I → J → ℕ) (h : box S cap p) (x : J) :
    lin k p S x ≤ disc k cap S x :=
  sum_le_sum (fun i hi => slope_bound (h i hi).1 (h i hi).2)

private theorem waived_zero (cap : I → ℚ) {x : J} (h : waived k R x) :
    disc k cap R x = 0 := by
  apply sum_eq_zero
  intro i hi
  have hh : (k i x : ℚ) ≤ 1 := by exact_mod_cast h i hi
  rw [max_eq_right (sub_nonpos.mpr hh), mul_zero]

private theorem lin_one {x z : J} (hp : box P cap p)
    (hx : ∀ a ∈ P, k a z ≤ k a x) : lin k p P z ≤ lin k p P x := by
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (hp a ha).1
  apply sub_le_sub_right
  exact_mod_cast hx a ha

private theorem lin_pair {x b z y : J} (hp : box P cap p)
    (hx : ∀ a ∈ P, k a z + k a y ≤ k a x + k a b) :
    lin k p P z + lin k p P y ≤ lin k p P x + lin k p P b := by
  unfold lin
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp a ha).1
  have hv : (k a z : ℚ) + k a y ≤ k a x + (k a b : ℚ) := by exact_mod_cast hx a ha
  linarith

variable [DecidableEq I]

private theorem insert_lin (k : I → J → ℕ) {i : I} (hi : i ∉ S)
    (p : I → ℚ) (t : ℚ) (x : J) :
    lin k (Function.update p i t) (insert i S) x =
      t * ((k i x : ℚ) - 1) + lin k p S x := by
  unfold lin
  rw [sum_insert hi, Function.update_self]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [Function.update_of_ne (show a ≠ i from fun e => hi (e ▸ ha))]

private theorem insert_box {i : I} (hp : box S cap p) {t : ℚ}
    (ht : 0 ≤ t) (ht' : t ≤ cap i) :
    box (insert i S) cap (Function.update p i t) := by
  intro a ha
  by_cases e : a = i
  · subst a
    rw [Function.update_self]
    exact ⟨ht, ht'⟩
  rw [Function.update_of_ne e]
  exact hp a ((mem_insert.mp ha).resolve_left e)


/-- Repeatedly split off one passage. The second comparison subtracts the
same avoiding reference every time. -/
private theorem repeated {A : J → Prop} {n : J → ℕ} {f : J → ℚ} {m t : ℚ}
    (unit : ∀ x, A x → n x = 1 → m ≤ f x)
    (split : ∀ x, A x → 2 ≤ n x →
      ∃ y, A y ∧ n y + 1 = n x ∧ f y ≤ f x + t)
    (x : J) (hx : A x) (hpos : 1 ≤ n x) :
    m ≤ f x + t * ((n x : ℚ) - 1) := by
  suffices ∀ d : ℕ, ∀ z, A z → n z = d + 1 →
      m ≤ f z + t * ((n z : ℚ) - 1) from
    this (n x - 1) x hx (by omega)
  intro d
  induction d with
  | zero =>
    intro z hz h
    simpa [h] using unit z hz h
  | succ d ih =>
    intro z hz h
    obtain ⟨y, hy, he, hf⟩ := split z hz (by omega)
    have hnext := ih y hy (by omega)
    have he' : (n y : ℚ) + 1 = n z := by exact_mod_cast he
    rw [← he']
    linarith

/-- Turn the two purely structural exchanges into the affine inequalities
needed for a lower bound. Only observations outside the contracted region
are used in this lemma. -/
private theorem split_price (ex : Exchange U k ell) {i : I} (hi : i ∈ U)
    (hr : R ⊆ U) (hc : closed ex.sub R) (hd : Disjoint R (ex.sub i))
    (hp : box P cap p) (hq : box S cap q)
    (hP : P ⊆ U \ ex.sub i) (hS : S ⊆ U \ ex.sub i)
    (hpR : Disjoint P R) (hsR : Disjoint S R) {m t : ℚ} {b : J}
    (hb : waived k R b) (hz : k i b = 0)
    (href : ell b + lin k p P b + lin k q S b ≤ m + t)
    (h : ∀ x, waived k R x → waived k (ex.sub i) x →
      m ≤ ell x + lin k p P x + lin k q S x)
    (x : J) (hx : waived k R x) (hn : 1 ≤ k i x) :
    m ≤ ell x + lin k p P x + lin k q S x + t * ((k i x : ℚ) - 1) := by
  refine repeated (f := fun z => ell z + lin k p P z + lin k q S z)
    (n := k i) (A := waived k R) ?_ ?_ x hx hn
  · intro j hj hj1
    obtain ⟨z, hrz, hdz, hl, hk⟩ := ex.repair i hi R hr hc hd j hj hj1
    refine (h z hrz hdz).trans (add_le_add (add_le_add hl (lin_one hp ?_)) (lin_one hq ?_))
    · intro a ha
      exact hk a (mem_sdiff.mp (hP ha)).1 (disjoint_left.mp hpR ha) (mem_sdiff.mp (hP ha)).2
    · intro a ha
      exact hk a (mem_sdiff.mp (hS ha)).1 (disjoint_left.mp hsR ha) (mem_sdiff.mp (hS ha)).2
  · intro j hj hj2
    obtain ⟨z, y, hrz, hdz, hry, he, hl, hk⟩ :=
      ex.switch i hi R hr hc hd j b hj hb hj2 hz
    refine ⟨y, hry, he, ?_⟩
    have h1 := lin_pair (z := z) (y := y) (x := j) (b := b) hp
      (fun a ha => hk a (mem_sdiff.mp (hP ha)).1 (disjoint_left.mp hpR ha) (mem_sdiff.mp (hP ha)).2)
    have h2 := lin_pair (z := z) (y := y) (x := j) (b := b) hq
      (fun a ha => hk a (mem_sdiff.mp (hS ha)).1 (disjoint_left.mp hsR ha) (mem_sdiff.mp (hS ha)).2)
    change ell y + lin k p P y + lin k q S y ≤ ell j + lin k p P j + lin k q S j + t
    linarith only [h1,h2,hl,href,h z hrz hdz]

private theorem disc_cut {T : Finset I} (ht : T ⊆ S)
    (k : I → J → ℕ) (cap : I → ℚ) (x : J) :
    disc k cap S x = disc k cap (S \ T) x + disc k cap T x :=
  (sum_sdiff ht).symm

omit [DecidableEq I] in
private theorem disc_sub {T : Finset I} (ht : T ⊆ S)
    (k : I → J → ℕ) (hc : ∀ i ∈ S, 0 ≤ cap i) (x : J) :
    disc k cap T x ≤ disc k cap S x :=
  sum_le_sum_of_subset_of_nonneg ht (fun i hi _ => mul_nonneg (hc i hi) (le_max_right _ _))

private theorem disc_erase {i : I} (hi : i ∈ S)
    (k : I → J → ℕ) (cap : I → ℚ) (x : J) :
    disc k cap S x = disc k cap (S.erase i) x +
      cap i * max ((k i x : ℚ) - 1) 0 :=
  (sum_erase_add _ _ hi).symm


variable [Fintype J]

/-- Price a single count by taking the smaller of the cap and the loss
from forbidding this passage; when it cannot be forbidden, use the cap. -/
private theorem one_price {A : J → Prop} {n : J → ℕ} {g f : J → ℚ} {m c : ℚ}
    (hc : 0 ≤ c)
    (h : ∀ x, A x → m ≤ g x + c * max ((n x : ℚ) - 1) 0)
    (hf : ∀ x, A x → f x ≤ g x)
    (hs : ∀ b, A b → n b = 0 → ∀ x, A x → 1 ≤ n x →
      m ≤ f x + (g b - m) * ((n x : ℚ) - 1)) :
    ∃ t, 0 ≤ t ∧ t ≤ c ∧ ∀ x, A x → m ≤ g x + t * ((n x : ℚ) - 1) := by
  classical
  by_cases capped : ∀ x, A x → n x = 0 → m + c ≤ g x
  · refine ⟨c, hc, le_rfl, ?_⟩
    intro x hx
    by_cases hz : n x = 0
    · have h' := capped x hx hz
      rw [hz, Nat.cast_zero]
      linarith
    have h' : (1 : ℚ) ≤ n x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    simpa [max_eq_left (sub_nonneg.mpr h')] using h x hx
  push_neg at capped
  obtain ⟨a, ha, haz, ha'⟩ := capped
  let S := (univ : Finset J).filter (fun x => A x ∧ n x = 0)
  have ain : a ∈ S := mem_filter.mpr ⟨mem_univ _, ha, haz⟩
  obtain ⟨b, hb, hmin⟩ := S.exists_min_image g ⟨a, ain⟩
  obtain ⟨hba, hbz⟩ := (mem_filter.mp hb).2
  have hb' : m ≤ g b := by simpa [hbz] using h b hba
  refine ⟨g b - m, sub_nonneg.mpr hb', by linarith [hmin a ain], ?_⟩
  intro x hx
  by_cases hz : n x = 0
  · have hbmin := hmin x (mem_filter.mpr ⟨mem_univ _, hx, hz⟩)
    rw [hz, Nat.cast_zero]
    linarith
  exact (hs b hba hbz x hx (Nat.one_le_iff_ne_zero.mpr hz)).trans
    (add_le_add_left (hf x hx) _)


/-- Three disjoint ledgers: S are the sets still to price; P the sets
with fixed prices; R the sets already restricted to at most one passage.
Both S and R are closed under taking descendants. -/
private theorem certify (hcap : ∀ i ∈ U, 0 ≤ cap i) (ex : Exchange U k ell)
    (m : ℚ) (S R P : Finset I) (p : I → ℚ)
    (hs : S ⊆ U) (hsc : closed ex.sub S)
    (hr : R ⊆ U) (hrc : closed ex.sub R) (hrs : Disjoint R S)
    (hp : P ⊆ U) (hps : Disjoint P S) (hpr : Disjoint P R) (hb : box P cap p)
    (h : ∀ x, waived k R x → m ≤ ell x + lin k p P x + disc k cap S x) :
    ∃ q, box S cap q ∧ ∀ x, waived k R x → m ≤ ell x + lin k p P x + lin k q S x := by
  induction S using Finset.strongInductionOn generalizing R P p with
  | _ S ih =>
    by_cases hne : S.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hne] at h ⊢
      refine ⟨fun _ => 0, by simp [box], ?_⟩
      simpa [disc, lin] using h
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun a => (ex.sub a).card) hne
    have hu := hs hi
    have hii := ex.self i hu
    have hsD := hsc i hi
    have hd : Disjoint R (ex.sub i) := hrs.mono_right hsD
    have hpd : Disjoint P (ex.sub i) := hps.mono_right hsD
    have hdel : closed ex.sub (S.erase i) := by
      intro a ha b hb
      obtain ⟨hne', has⟩ := mem_erase.mp ha
      refine mem_erase.mpr ⟨?_, hsc a has hb⟩
      intro e
      subst b
      exact (not_lt.mpr (hmax a has)) (ex.smaller a (hs has) i hb (Ne.symm hne'))
    let O := S \ ex.sub i
    have ho : O ⊆ S := sdiff_subset
    have hoe : O ⊆ S.erase i := by
      intro a ha
      refine mem_erase.mpr ⟨?_, ho ha⟩
      intro e
      subst a
      exact (mem_sdiff.mp ha).2 hii
    have hoc : closed ex.sub O := by
      intro a ha b hb
      refine mem_sdiff.mpr ⟨hsc a (ho ha) hb, ?_⟩
      intro hbi
      have hia := (ex.laminar i hu a (hs (ho ha)) b hbi hb).resolve_right (mem_sdiff.mp ha).2
      exact (mem_erase.mp (hdel a (hoe ha) hia)).1 rfl
    have hor : Disjoint R O := hrs.mono_right ho
    have hro : Disjoint (R ∪ ex.sub i) O := disjoint_union_left.mpr ⟨hor, disjoint_sdiff⟩
    have hrc' : closed ex.sub (R ∪ ex.sub i) := by
      intro a ha
      rcases mem_union.mp ha with h1 | h2
      · exact (hrc a h1).trans subset_union_left
      · exact (ex.nested i hu a h2).trans subset_union_right
    have h1 : ∀ x, waived k (R ∪ ex.sub i) x →
        m ≤ ell x + lin k p P x + disc k cap O x := by
      intro x hx
      have hrx : waived k R x := fun a ha => hx a (mem_union_left _ ha)
      have hdx : waived k (ex.sub i) x := fun a ha => hx a (mem_union_right _ ha)
      have ht := h x hrx
      rw [disc_cut hsD, waived_zero cap hdx, add_zero] at ht
      exact ht
    have hlt : O ⊂ S := ⟨ho, fun he => (mem_sdiff.mp (he hi)).2 hii⟩
    obtain ⟨q, hq, hq'⟩ := ih O hlt (R ∪ ex.sub i) P p (ho.trans hs) hoc
      (union_subset hr (ex.base i hu)) hrc' hro hp (hps.mono_right ho)
      (disjoint_union_right.mpr ⟨hpr, hpd⟩) hb h1
    let f := fun x => ell x + lin k p P x + lin k q O x
    let g := fun x => ell x + lin k p P x + disc k cap (S.erase i) x
    have hf : ∀ x, waived k R x → f x ≤ g x := by
      intro x _
      exact add_le_add_right ((weak k hq x).trans
        (disc_sub hoe k (fun a ha => hcap a (hs (mem_of_mem_erase ha))) x)) _
    have hlo : ∀ x, waived k R x → m ≤ g x + cap i * max ((k i x : ℚ) - 1) 0 := by
      intro x hx
      have hh := h x hx
      rw [disc_erase hi, ← add_assoc] at hh
      exact hh
    have hstep : ∀ b, waived k R b → k i b = 0 →
        ∀ x, waived k R x → 1 ≤ k i x → m ≤ f x + (g b - m) * ((k i x : ℚ) - 1) := by
      intro b hbr hbz
      refine split_price ex hu hr hrc hd hb hq ?_ ?_ hpr hor.symm hbr hbz ?_ ?_
      · exact fun a ha => mem_sdiff.mpr ⟨hp ha, disjoint_left.mp hpd ha⟩
      · exact fun a ha => mem_sdiff.mpr ⟨hs (ho ha), (mem_sdiff.mp ha).2⟩
      · rw [add_sub_cancel]
        exact hf b hbr
      · intro x hrx hdx
        exact hq' x (fun a ha => (mem_union.mp ha).elim (hrx a) (hdx a))
    obtain ⟨t, ht, ht', hprice⟩ := one_price (hcap i hu) hlo hf hstep
    have hni : i ∉ P := disjoint_left.mp hps.symm hi
    have hnr : i ∉ R := disjoint_left.mp hrs.symm hi
    have h2 : ∀ x, waived k R x → m ≤
        ell x + lin k (Function.update p i t) (insert i P) x + disc k cap (S.erase i) x := by
      intro x hx
      rw [insert_lin k hni]
      have hmix := hprice x hx
      unfold g at hmix
      linarith only [hmix]
    obtain ⟨v, hv, hv'⟩ := ih (S.erase i) (erase_ssubset hi) R (insert i P) (Function.update p i t)
      ((erase_subset i S).trans hs) hdel hr hrc (hrs.mono_right (erase_subset i S))
      (insert_subset hu hp)
      (disjoint_insert_left.mpr ⟨notMem_erase i S, hps.mono_right (erase_subset i S)⟩)
      (disjoint_insert_left.mpr ⟨hnr, hpr⟩) (insert_box hb ht ht') h2
    refine ⟨Function.update v i t, ?_, ?_⟩
    · simpa only [insert_erase hi] using (insert_box hv ht ht')
    intro x hx
    have hh := hv' x hx
    rw [insert_lin k hni] at hh
    have hvins := insert_lin k (notMem_erase i S) v t x
    rw [insert_erase hi] at hvins
    rw [hvins]
    linarith only [hh]

/-- Joint witnesses of a minimum discounted outcome and a maximum price:
the left is no larger than the affine cost of *any* outcome at these prices. -/
theorem minmax [Nonempty J] (hcap : ∀ i ∈ U, 0 ≤ cap i) (ex : Exchange U k ell) :
    ∃ j : J, ∃ p : I → ℚ, box U cap p ∧
      ∀ x, ell j + disc k cap U j ≤ ell x + lin k p U x := by
  obtain ⟨j, _, hj⟩ := (univ : Finset J).exists_min_image
    (fun x => ell x + disc k cap U x) univ_nonempty
  have h : ∀ x, waived k ∅ x → ell j + disc k cap U j ≤
      ell x + lin k (fun _ => 0) ∅ x + disc k cap U x := by
    intro x _
    simpa [lin] using hj x (mem_univ _)
  obtain ⟨p, hp, hp'⟩ := certify hcap ex _ U ∅ ∅ (fun _ => 0)
    (Subset.refl _) ex.base (empty_subset _) (by simp [closed]) (by simp)
    (empty_subset _) (by simp) (by simp) (by simp [box]) h
  refine ⟨j, p, hp, ?_⟩
  intro x
  simpa [lin] using hp' x (by simp [waived])

end PCTSP.Pricing

