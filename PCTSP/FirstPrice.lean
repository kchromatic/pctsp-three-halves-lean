module

public import PCTSP.FirstTrace

@[expose] public section

/-!
Cost of one parity subset and the tree together (§4.2–4.3).
The two uses of a common edge can have opposite orientations.
-/

namespace PCTSP.First
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {r : V} {c : E → ℚ} {β y : V → ℚ}
         {K T R : Finset V} {B : Finset E}

def marks (K : Finset V) (y : V → ℚ) (t : ℚ) := K.filter fun v => t ≤ y v

def rate (K : Finset V) (y : V → ℚ) (t : ℚ) (v : V) : ℚ :=
  if v ∈ K then 2 + (if y v < t then 2 else 0) else 0

def Trace.debit (a : Trace g r c β K T B) (v : V) := ∑ C ∈ a.fam, a.pay C v

/-- Arcs kept after omission of the high vertices' parity demands. -/
structure Copies (a : Trace g r c β K T B) (R : Finset V) where
  I : Finset E
  head : E → V
  sub : I ⊆ B
  ends : ∀ e ∈ I, head e = g.a e ∨ head e = g.b e
  one : ∀ C ∈ a.fam, enter g I head C ≤ 1
  zero : ∀ C ∈ a.fam, ¬Disjoint R C → enter g I head C = 0
  parity : ∀ C : Finset V, Disjoint R C →
    (I ∩ g.cut C).card % 2 = (T ∩ C).card % 2

variable (a : Trace g r c β K T B)

theorem selectCopies (hK : R ⊆ K) (hr : r ∈ R) : Nonempty (Copies a R) := by
  let f := a.rescan R hK hr
  obtain ⟨I, hi, hp⟩ := lowParity (fun v hv => f.reach v (a.terminals hv))
  exact ⟨⟨I, f.head, Subset.trans hi f.sub, fun e he => f.ends e (hi he),
    fun C hC => le_trans (enter_mono hi) (f.one C hC),
    fun C hC h => Nat.eq_zero_of_le_zero (le_trans (enter_mono hi) (f.zero C hC h).le),
    hp⟩⟩

include a in
private theorem misses {C : Finset V} (h : Disjoint K C) {I : Finset E}
    (hi : I ⊆ B) (head : E → V) : enter g I head C = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply le_trans enter_le
  have hh : I ∩ g.cut C = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨hei, hec⟩ := mem_inter.mp he
    obtain ⟨ha, hb⟩ := a.support e (hi hei)
    simp [Graph.cut, disjoint_left.mp h ha, disjoint_left.mp h hb] at hec
  simp [hh]

/-- At two entrances the first three crossings force a fourth by parity. -/
theorem fourth (p : Copies a R) (hr : r ∈ R) (C : Finset V)
    (hC : C ∈ a.fam) (fr : a.grow C < a.elapsed C) :
    2 * (enter g B a.head C + enter g p.I p.head C) ≤
      (B ∩ g.cut C).card + (p.I ∩ g.cut C).card := by
  by_cases h : Disjoint K C
  · rw [misses a h (Subset.refl _) a.head, misses a h p.sub p.head]
    simp
  by_cases hrc : r ∈ C
  · have hh : ¬Disjoint R C := fun d => disjoint_left.mp d hr hrc
    rw [a.zero C hC hrc, p.zero C hC hh]
    simp
  have hB := a.frozen C hC fr hrc h
  have h1 := a.one C hC
  have h2 := p.one C hC
  by_cases hz : enter g p.I p.head C = 0
  · omega
  have hd : Disjoint R C := by
    by_contra hn
    exact hz (p.zero C hC hn)
  have he : enter g p.I p.head C ≤ (p.I ∩ g.cut C).card := enter_le
  have hp := (a.parity C).trans (p.parity C hd).symm
  omega

/-- The two-orientation entrance charge for the multiset. -/
theorem charge (p : Copies a R) (hr : r ∈ R) :
    (∑ e ∈ B, c e) + (∑ e ∈ p.I, c e) ≤
      ∑ C ∈ a.fam, a.grow C *
        (2 * ((enter g B a.head C : ℚ) + enter g p.I p.head C)) := by
  have ti := tight_cost g c a.fam a.grow p.I fun e he => a.tight e (p.sub he)
  rw [tight_cost g c a.fam a.grow B a.tight, ti, ← sum_add_distrib,
    ← sub_nonpos, ← sum_sub_distrib]
  let d := fun C => imbalance g B a.head C + imbalance g p.I p.head C
  have cons : ∑ C ∈ a.fam, a.elapsed C * d C = 0 := by
    simp only [d, mul_add, sum_add_distrib, conservation g a.fam a.elapsed B a.head a.equal a.ends,
      conservation g a.fam a.elapsed p.I p.head a.equal p.ends, add_zero]
  refine le_trans (b := ∑ C ∈ a.fam, a.elapsed C * d C) ?_ cons.le
  refine sum_le_sum fun C hC => ?_
  have h : a.grow C * d C ≤ a.elapsed C * d C := by
    rcases (a.short C hC).eq_or_lt with he | hl
    · rw [he]
    · apply mul_le_mul_of_nonneg_right hl.le
      have hh : 2 * ((enter g B a.head C : ℚ) + enter g p.I p.head C) ≤
          ((B ∩ g.cut C).card : ℚ) + (p.I ∩ g.cut C).card := by
        exact_mod_cast fourth a p hr C hC hl
      simp only [d, imbalance]
      linarith
  simp only [d, imbalance] at h ⊢
  linarith


/-- Charge every unit of the active lifetime to its payer. -/
theorem perThreshold {t : ℚ} (p : Copies a (marks K y t)) (hr : r ∈ marks K y t) :
    (∑ e ∈ B, c e) + (∑ e ∈ p.I, c e) ≤
      ∑ v, a.debit v * rate K y t v := by
  refine le_trans (charge a p hr) ?_
  simp only [Trace.debit, sum_mul]
  rw [sum_comm (s := univ)]
  refine sum_le_sum fun C hC => ?_
  by_cases hrc : r ∈ C
  · have hh : ¬Disjoint (marks K y t) C := fun d => disjoint_left.mp d hr hrc
    rw [a.zero C hC hrc, p.zero C hC hh]
    simp only [Nat.cast_zero, add_zero, mul_zero]
    refine sum_nonneg fun v _ => mul_nonneg (a.positive C hC v) ?_
    unfold rate
    split_ifs <;> norm_num
  have hp := a.paid C hC
  rw [ite_eq_right hrc] at hp
  rw [← hp, sum_mul]
  refine sum_le_sum fun v _ => ?_
  rcases (a.positive C hC v).eq_or_lt with hv | hv
  · simp [← hv]
  apply mul_le_mul_of_nonneg_left _ hv.le
  by_cases hK : v ∈ K
  · have h1 : (enter g B a.head C : ℚ) ≤ 1 := by exact_mod_cast a.one C hC
    have h2 : (enter g p.I p.head C : ℚ) ≤ 1 := by exact_mod_cast p.one C hC
    by_cases hlow : y v < t
    · simp only [rate, ite_eq_left hK, ite_eq_left hlow]
      linarith
    have hR : v ∈ marks K y t := mem_filter.mpr ⟨hK, le_of_not_gt hlow⟩
    have hh : ¬Disjoint (marks K y t) C :=
      fun d => disjoint_left.mp d hR (a.member C hC v hv)
    simp only [rate, ite_eq_left hK, ite_eq_right hlow, p.zero C hC hh, Nat.cast_zero]
    linarith
  · have hd := a.outside C hC v hK hv
    simp [rate, hK, misses a hd (Subset.refl _) a.head, misses a hd p.sub p.head]

/-- Every positive LP-threshold test admits a suitable subset of the tree.
The implication also handles unused thresholds, avoiding dependent indexing. -/
theorem oneThreshold (hyr : y r = 1) (t : ℚ) :
    ∃ I : Finset E, t ≤ 1 → I ⊆ B ∧
      (∀ S : Finset V, Disjoint (marks K y t) S →
        (I ∩ g.cut S).card % 2 = (T ∩ S).card % 2) ∧
      (∑ e ∈ B, c e) + (∑ e ∈ I, c e) ≤ ∑ v, a.debit v * rate K y t v := by
  by_cases ht : t ≤ 1
  · have hr : r ∈ marks K y t := mem_filter.mpr ⟨a.root, by rwa [hyr]⟩
    obtain ⟨p⟩ := selectCopies a (filter_subset _ _) hr
    exact ⟨p.I, fun _ => ⟨p.sub, p.parity, perThreshold a p hr⟩⟩
  exact ⟨∅, fun h => (ht h).elim⟩

end PCTSP.First
