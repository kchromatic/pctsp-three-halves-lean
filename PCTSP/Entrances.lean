module

public import PCTSP.Basic

@[expose] public section

/-!
Charging by entrances, §3.3. We can sum over all growth sets instead of
subdividing time at every event. Every vertex belongs to precisely one component
at each instant, so its sum of component lifetimes is the common horizon.
This observation proves the required conservation law separately for every arc.
-/

namespace PCTSP.First

open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Number of edges of F that cross into C, using the specified heads. -/
def enter (g : Graph V E) (F : Finset E) (head : E → V) (C : Finset V) : ℕ :=
  ((F ∩ g.cut C).filter fun e => head e ∈ C).card

lemma enter_mono {g : Graph V E} {F B : Finset E} {head : E → V} {C : Finset V}
    (h : F ⊆ B) : enter g F head C ≤ enter g B head C :=
  card_le_card <| filter_subset_filter _ (inter_subset_inter h (Subset.refl _))

lemma enter_le {g : Graph V E} {F : Finset E} {head : E → V} {C : Finset V} :
    enter g F head C ≤ (F ∩ g.cut C).card :=
  card_le_card (filter_subset _ _)

/-- Total number crossing minus twice the number entering is exits minus entrances. -/
def imbalance (g : Graph V E) (F : Finset E) (head : E → V) (C : Finset V) : ℚ :=
  ((F ∩ g.cut C).card : ℚ) - 2 * enter g F head C

private lemma atomic (g : Graph V E) (e : E) (w : V) (C : Finset V) (d : ℚ)
    (endpt : w = g.a e ∨ w = g.b e) :
    d * ((if e ∈ g.cut C then (1:ℚ) else 0)
      - 2 * (if e ∈ g.cut C then (if w ∈ C then (1:ℚ) else 0) else 0)) =
    (if g.a e ∈ C then d else 0) + (if g.b e ∈ C then d else 0)
      - 2 * (if w ∈ C then d else 0) := by
  rcases endpt with rfl | rfl <;>
    by_cases ha : g.a e ∈ C <;> by_cases hb : g.b e ∈ C <;>
    simp [Graph.cut, ha, hb] <;> ring

lemma conservation (g : Graph V E) (fam : Finset (Finset V)) (elapsed : Finset V → ℚ)
    (F : Finset E) (head : E → V)
    (equal : ∀ u v : V, (∑ C ∈ fam, if u ∈ C then elapsed C else 0) =
      ∑ C ∈ fam, if v ∈ C then elapsed C else 0)
    (ends : ∀ e ∈ F, head e = g.a e ∨ head e = g.b e) :
    ∑ C ∈ fam, elapsed C * imbalance g F head C = 0 := by
  have count (C : Finset V) : imbalance g F head C =
      ∑ e ∈ F, ((if e ∈ g.cut C then (1:ℚ) else 0)
      - 2 * (if e ∈ g.cut C then (if head e ∈ C then (1:ℚ) else 0) else 0)) := by
    rw [sum_sub_distrib, ← mul_sum, sum_boole, ← sum_filter, sum_boole]
    simp only [filter_mem_eq_inter, imbalance, enter]
  simp_rw [count, Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun e he => ?_
  simp_rw [atomic g e (head e) _ _ (ends e he)]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, equal (g.a e) (head e),
    equal (g.b e) (head e)]
  ring

lemma tight_cost (g : Graph V E) (c : E → ℚ) (fam : Finset (Finset V))
    (grow : Finset V → ℚ) (F : Finset E)
    (tight : ∀ e ∈ F, c e = ∑ C ∈ fam, if e ∈ g.cut C then grow C else 0) :
    ∑ e ∈ F, c e = ∑ C ∈ fam, grow C * ((F ∩ g.cut C).card : ℚ) := by
  rw [sum_congr rfl tight, sum_comm]
  refine sum_congr rfl fun C _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_comm]

lemma singleCharge (g : Graph V E) (c : E → ℚ) (fam : Finset (Finset V))
    (elapsed grow : Finset V → ℚ) (F : Finset E) (head : E → V)
    (equal : ∀ u v : V, (∑ C ∈ fam, if u ∈ C then elapsed C else 0) =
      ∑ C ∈ fam, if v ∈ C then elapsed C else 0)
    (short : ∀ C ∈ fam, grow C ≤ elapsed C)
    (tight : ∀ e ∈ F, c e = ∑ C ∈ fam, if e ∈ g.cut C then grow C else 0)
    (ends : ∀ e ∈ F, head e = g.a e ∨ head e = g.b e)
    (balance : ∀ C ∈ fam, grow C < elapsed C → 2 * enter g F head C ≤ (F ∩ g.cut C).card) :
    (∑ e ∈ F, c e) ≤ 2 * ∑ C ∈ fam, grow C * (enter g F head C : ℚ) := by
  rw [tight_cost g c fam grow F tight, ← sub_nonpos, mul_sum, ← sum_sub_distrib]
  refine le_trans (b := ∑ C ∈ fam, elapsed C * imbalance g F head C) ?_
    (conservation g fam elapsed F head equal ends).le
  refine sum_le_sum fun C hC => ?_
  have h : grow C * imbalance g F head C ≤ elapsed C * imbalance g F head C := by
    rcases (short C hC).eq_or_lt with he | hl
    · rw [he]
    · apply mul_le_mul_of_nonneg_right hl.le
      exact sub_nonneg.mpr (by exact_mod_cast balance C hC hl)
  unfold imbalance at *
  linarith

end PCTSP.First
