module

public import PCTSP.RecoverPrice

@[expose] public section

/-!
# Transport under integer sign preservation

This file proves the combinatorial interface to Frank–Tardos reduction.
The external algorithm producing small weights is separate from the
claim that such a change preserves the instance and its optimal answers.
-/
namespace PCTSP.Recovery
open Finset Model

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
  {g : Graph V E} {T : Finset V} {J K : Finset E} {l l' : E → ℚ}
  {U : Finset (Finset V)} {d d' : Finset V → ℚ}

/-- One coordinate per label and per toll region. -/
def testWeight (U : Finset (Finset V)) (l : E → ℚ) (d : Finset V → ℚ)
    (a : E → ℤ) (b : Finset V → ℤ) : ℚ :=
  (∑ e, l e * a e) + ∑ S ∈ U, d S * b S

def SameSign (s t : ℚ) : Prop := (0 ≤ s ↔ 0 ≤ t) ∧ (s = 0 ↔ t = 0)

/-- Sign preservation is required on a bounded integer box only. -/
def WeightOrder (U : Finset (Finset V)) (l : E → ℚ) (d : Finset V → ℚ)
    (l' : E → ℚ) (d' : Finset V → ℚ) : Prop :=
  ∀ (a : E → ℤ) (b : Finset V → ℤ),
    (∀ e, |a e| ≤ (Fintype.card E : ℤ) + 1) →
    (∀ S ∈ U, |b S| ≤ (Fintype.card E : ℤ) + 1) →
    SameSign (testWeight U l d a b) (testWeight U l' d' a b)

namespace WeightOrder

omit [DecidableEq V] in
theorem edge (hw : WeightOrder U l d l' d') (e : E) : SameSign (l e) (l' e) := by
  have h := hw (fun i => if i = e then 1 else 0) (fun _ => 0)
    (fun i => by by_cases h : i = e <;> simp [h]; omega) (fun _ _ => by simp; omega)
  simpa [testWeight] using h

omit [DecidableEq E] in
theorem region (hw : WeightOrder U l d l' d') (S : Finset V) (hs : S ∈ U) :
    SameSign (d S) (d' S) := by
  have h := hw (fun _ => 0) (fun A => if A = S then 1 else 0)
    (fun _ => by simp; omega) (fun A _ => by by_cases h : A = S <;> simp [h]; omega)
  simpa [testWeight,hs] using h

private def pick (J : Finset E) (e : E) : ℤ := if e ∈ J then 1 else 0

private def charge (g : Graph V E) (J : Finset E) (S : Finset V) : ℤ :=
  ((J ∩ g.cut S).card - 2 : ℕ)

private theorem test_score (g : Graph V E) (U : Finset (Finset V)) (l : E → ℚ)
    (d : Finset V → ℚ) (J : Finset E) :
    testWeight U l d (pick J) (charge g J) = score g l U d J := by
  unfold testWeight score
  congr 1
  · simp [cost,pick,ind]
  · apply sum_congr rfl
    intro S _
    rw [mass_ind]
    unfold charge
    congr 1
    let k := (J ∩ g.cut S).card
    change ((((k - 2 : ℕ) : ℤ) : ℚ)) = max ((k : ℚ) - 2) 0
    rw [Int.cast_natCast]
    rcases le_total 2 k with h | h
    · have h' : (2 : ℚ) ≤ k := by exact_mod_cast h
      rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr h')]
      norm_num
    · have h' : (k : ℚ) ≤ 2 := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h,max_eq_right (sub_nonpos.mpr h'),Nat.cast_zero]

private theorem diff (g : Graph V E) (U : Finset (Finset V)) (l : E → ℚ)
    (d : Finset V → ℚ) (J K : Finset E) :
    testWeight U l d (pick J - pick K) (charge g J - charge g K) =
      score g l U d J - score g l U d K := by
  rw [← test_score,← test_score]
  simp only [testWeight,Pi.sub_apply,Int.cast_sub,mul_sub,sum_sub_distrib]
  ring

/-- This comparison holds simultaneously for all edge sets, in
particular for every pair of joins in every deletion subgraph. -/
theorem compare (hw : WeightOrder U l d l' d') (g : Graph V E) (J K : Finset E) :
    score g l U d J ≤ score g l U d K ↔ score g l' U d' J ≤ score g l' U d' K := by
  have h := hw (pick K - pick J) (charge g K - charge g J)
  have he (e : E) : |(pick K - pick J) e| ≤ (Fintype.card E : ℤ) + 1 := by
    simp only [Pi.sub_apply,pick]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> omega
  have hS (S : Finset V) (_ : S ∈ U) :
      |(charge g K - charge g J) S| ≤ (Fintype.card E : ℤ) + 1 := by
    simp only [Pi.sub_apply,charge]
    have hj := card_le_univ (J ∩ g.cut S)
    have hk := card_le_univ (K ∩ g.cut S)
    exact abs_le.mpr (by constructor <;> omega)
  simpa only [diff,sub_nonneg] using (h he hS).1

theorem best (hw : WeightOrder U l d l' d') :
    Best g T l U d J ↔ Best g T l' U d' J := by
  exact ⟨fun h => ⟨h.1, fun K hK => (hw.compare g J K).mp (h.2 K hK)⟩,
    fun h => ⟨h.1, fun K hK => (hw.compare g J K).mpr (h.2 K hK)⟩⟩

theorem inside (hw : WeightOrder U l d l' d') {D : Finset E}
    (hi : Inside g U l D) : Inside g U l' D := by
  intro C hc S hs hn
  obtain ⟨e,he,ha,hb,h0⟩ := hi C hc S hs hn
  exact ⟨e,he,ha,hb,(hw.edge e).2.mp h0⟩

/-- Running the price algorithm with the reduced weights and any exact
price oracle returns an optimal forest for the original instance. -/
theorem recovery [Fintype V] (hw : WeightOrder U l d l' d')
    (hconn : Connected g) (he : Even T.card)
    (hne : ∀ C ∈ U, C.Nonempty)
    (hlam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hl : ∀ e, 0 ≤ l e)
    (hd : ∀ A ∈ U, 0 ≤ d A) (hf : Contraction.FreeInterior g U l) :
    ∃ D p, Fundamental g D p ∧ Spans g D ∧ Inside g U l D ∧
      (∃ oracle, PriceOracle g T l' U d' D oracle) ∧
      ∀ oracle, PriceOracle g T l' U d' D oracle →
        let r := recover g T D p oracle (univ \ D).toList
        Best g T l U d r.1 ∧
        (∀ K ⊆ r.1, (∀ S, Even (K ∩ g.cut S).card) → K = ∅) ∧
        r.2.length ≤ Fintype.card E + 1 ∧
        (∀ X ∈ r.2, D ⊆ X ∧ Spans g X ∧ Inside g U l X) := by
  have hl' : ∀ e, 0 ≤ l' e := fun e => (hw.edge e).1.mp (hl e)
  have hd' : ∀ A ∈ U, 0 ≤ d' A := fun A ha => (hw.region A ha).1.mp (hd A ha)
  have hf' : Contraction.FreeInterior g U l' := by
    intro C hc S hs hn
    obtain ⟨e,he',ha,hb,h0⟩ := hf C hc S hs hn
    exact ⟨e,he',ha,hb,(hw.edge e).2.mp h0⟩
  have hr : WeightOrder U l' d' l d :=
    fun a b ha hb => ⟨(hw a b ha hb).1.symm,(hw a b ha hb).2.symm⟩
  obtain ⟨D,p,hp,hspan,hi,hex,hrec⟩ := price_recovery hconn he hne hlam ht hl' hd' hf'
  refine ⟨D,p,hp,hspan,hr.inside hi,hex,?_⟩
  intro oracle ho
  obtain ⟨hb,ha,hcount,hq⟩ := hrec oracle ho
  exact ⟨hw.best.mpr hb,ha,hcount,fun X hx =>
    ⟨(hq X hx).1,(hq X hx).2.1,hr.inside (hq X hx).2.2⟩⟩

end WeightOrder
end PCTSP.Recovery

