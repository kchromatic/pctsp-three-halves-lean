module

public import PCTSP.Joins
public import PCTSP.Pricing
public import PCTSP.Second

@[expose] public section

/-! Relate the price theorem to actual edge sets. Minimize the number of
edges as a secondary objective; the resulting minimizer has no nonempty
even subgraph and all its nontrivial components meet the terminals. -/
namespace PCTSP.Model
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {T K W : Finset V} {J : Finset E}
    {l c : E → ℚ} {π : V → ℚ} {U : Finset (Finset V)} {dur : Finset V → ℚ}

def score (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (d : Finset V → ℚ) (H : Finset E) :=
  cost l (ind H) + ∑ S ∈ U, d S * max (mass (ind H) (g.cut S) - 2) 0

def Best (g : Graph V E) (T : Finset V) (l : E → ℚ)
    (U : Finset (Finset V)) (d : Finset V → ℚ) (J : Finset E) : Prop :=
  Join g T J ∧ ∀ H, Join g T H → score g l U d J ≤ score g l U d H

/-- An inclusion-minimal join. -/
def Minimal (g : Graph V E) (T : Finset V) (J : Finset E) : Prop :=
  ∀ H ⊆ J, Join g T H → H = J

lemma score_mono (hl : ∀ e, 0 ≤ l e) (hd : ∀ S ∈ U, 0 ≤ dur S)
    {H : Finset E} (h : H ⊆ J) : score g l U dur H ≤ score g l U dur J := by
  unfold score
  rw [cost_ind,cost_ind]
  apply add_le_add (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hl i))
  refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (hd S hS)
  rw [mass_ind,mass_ind]
  exact sub_le_sub (Nat.cast_le.mpr (card_le_card (inter_subset_inter h (Subset.refl _)))) le_rfl

/-- Existence by finite minimization; no efficiency assertion. -/
theorem optimal_join (hj : Join g T J) (hl : ∀ e, 0 ≤ l e) (hd : ∀ S ∈ U, 0 ≤ dur S) :
    ∃ H, Best g T l U dur H ∧ Minimal g T H := by
  classical
  let A := univ.filter (Join g T)
  obtain ⟨I,hi,ho⟩ := A.exists_min_image (score g l U dur)
    ⟨J, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let B := A.filter fun H => score g l U dur H ≤ score g l U dur I
  obtain ⟨H,hh,hc⟩ := B.exists_min_image card ⟨I, mem_filter.mpr ⟨hi,le_rfl⟩⟩
  have hh' := mem_filter.mp hh
  refine ⟨H,⟨(mem_filter.mp hh'.1).2,fun D hD =>
    hh'.2.trans (ho D (mem_filter.mpr ⟨mem_univ _,hD⟩))⟩,?_⟩
  exact fun D hD hJ => eq_of_subset_of_card_le hD (hc D (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hJ⟩,(score_mono hl hd hD).trans hh'.2⟩))

lemma Minimal.acyclic (hm : Minimal g T J) (hj : Join g T J)
    {H : Finset E} (h : H ⊆ J) (he : ∀ S, Even (H ∩ g.cut S).card) : H = ∅ := by
  have hrem : Join g T (J \ H) := by
    intro S
    have hh : (J \ H) ∩ g.cut S = (J ∩ g.cut S) \ (H ∩ g.cut S) := by
      ext i
      by_cases hi : i ∈ g.cut S <;> simp [hi,and_assoc]
    rw [hh]
    have heq := card_sdiff_add_card_inter (J ∩ g.cut S) (H ∩ g.cut S)
    rw [inter_eq_right.mpr (inter_subset_inter h (Subset.refl _))] at heq
    have h1 := card_le_card (inter_subset_inter h (Subset.refl (g.cut S)))
    have h2 := Nat.even_iff.mp (he S)
    have h3 := hj S
    omega
  have h' := hm _ sdiff_subset hrem
  ext i
  simp only [notMem_empty,iff_false]
  intro hi
  exact (mem_sdiff.mp (show i ∈ J \ H by rw [h']; exact h hi)).2 hi

lemma Minimal.reaches (hm : Minimal g T J) (hj : Join g T J) (S : Finset V)
    (hs : Disjoint S T) {e : E} (he : e ∈ J) (hs' : g.a e ∈ S ∨ g.b e ∈ S) :
    (J ∩ g.cut S).Nonempty := by
  by_contra hn
  have internal (i : E) (hi : i ∈ J) : g.a i ∈ S ↔ g.b i ∈ S := by
    constructor
    · exact fun a => by_contra fun b =>
        hn ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,.inl ⟨a,b⟩⟩⟩⟩
    · exact fun b => by_contra fun a =>
        hn ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,.inr ⟨b,a⟩⟩⟩⟩
  let H := J.filter fun i => g.a i ∈ S
  have heven : ∀ A, Even (H ∩ g.cut A).card := by
    intro A
    have hcut : H ∩ g.cut A = J ∩ g.cut (S ∩ A) := by
      ext i
      by_cases hi : i ∈ J
      · by_cases hb : g.b i ∈ S <;> simp [H,hi,Graph.cut,internal i hi,hb]
      · simp [H,hi]
    rw [Nat.even_iff,hcut,hj]
    have hT : Disjoint T (S ∩ A) := hs.symm.mono_right inter_subset_left
    simp [disjoint_iff_inter_eq_empty.mp hT]
  have hEmpty := hm.acyclic hj (filter_subset _ _) heven
  have hm' : e ∈ H := mem_filter.mpr ⟨he,hs'.elim id (internal e he).mpr⟩
  change H = ∅ at hEmpty
  rw [hEmpty] at hm'
  simp at hm'

lemma score_eq (g : Graph V E) (l : E → ℚ) (dur : Finset V → ℚ)
    (ht : ∀ S ∈ U, Disjoint S T) (j : JoinSpace g T) :
    score g l U dur j.val = length g T l j +
      Pricing.disc (passages g T) (fun S => 2 * dur S) U j := by
  unfold score length Pricing.disc
  congr 1
  apply sum_congr rfl
  intro S hs
  rw [twice_passages j (ht S hs)]
  by_cases h : (passages g T S j : ℚ) ≤ 1
  · rw [max_eq_right (by linarith : 2 * (passages g T S j : ℚ) - 2 ≤ 0),
        max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ 2 * (passages g T S j : ℚ) - 2),
        max_eq_left (by linarith : 0 ≤ (passages g T S j : ℚ) - 1)]
    ring

variable [Fintype V] {F : Finset E}

theorem fractional_join (d : Second.Data g K W c π (ind J) (ind F))
    (ht : T ⊆ K) (hj : Best g T d.reduced d.sets d.dur J)
    (ex : Pricing.Exchange d.sets (passages g T) (length g T d.reduced))
    (ej : JoinDomination g T) (z : E → ℚ) (hz : ∀ e, 0 ≤ z e)
    (ho : ∀ S, oddCut T S → 1 ≤ mass z (g.cut S)) :
    d.obj (ind J) ≤ d.obj z := by
  classical
  letI : Nonempty (JoinSpace g T) := ⟨⟨J,hj.1⟩⟩
  have ht' : ∀ S ∈ d.sets, Disjoint S T := fun S hs => (d.outside S hs).mono_right ht
  have hcap : ∀ S ∈ d.sets, 0 ≤ 2 * d.dur S :=
    fun S hs => mul_nonneg (by norm_num) (d.dur_nonneg S hs)
  obtain ⟨j,p,hp,h⟩ := Pricing.minmax hcap ex
  have hb : d.obj (ind J) ≤ length g T d.reduced j +
      Pricing.disc (passages g T) (fun S => 2 * d.dur S) d.sets j := by
    rw [← score_eq _ _ _ ht']
    exact hj.2 j.val j.property
  let f := fun S => p S / 2
  apply Second.fractional d (fun X => ∃ j : JoinSpace g T, X = ind j.val) f
  · intro S hs
    have hh : 0 ≤ p S ∧ p S ≤ 2 * d.dur S := hp S hs
    unfold f
    constructor <;> linarith
  · rintro _ ⟨a,rfl⟩
    refine le_trans (add_le_add (hb.trans (h a)) le_rfl) ?_
    rw [d.priced_cost,add_assoc]
    apply add_le_add le_rfl
    unfold Pricing.lin
    rw [mul_sum,← sum_add_distrib]
    apply le_of_eq
    apply sum_congr rfl
    intro S hs
    rw [twice_passages a (ht' S hs)]
    unfold f
    ring
  · intro l hl
    obtain ⟨a,ha⟩ := ej z hz ho l hl
    exact ⟨ind a.val,⟨a,rfl⟩,ha⟩

end PCTSP.Model
