module

public import PCTSP.RuntimeInputV9
public import PCTSP.ExecutableSupplementV7
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

@[expose] public section

/-! Exact finite threshold distribution with binary rational computation.
Zero mass at threshold zero is omitted. Each positive endpoint is enumerated
once, and its weight is the width of the preceding interval. -/
namespace PCTSP.RuntimeInputV9
open Finset Turing.MultiTapeTM ComputableInPolyTime
open ExecutableSupplementV7

def thresholdList (ys : List ℚ) : List ℚ :=
  (((1::ys).filter fun t => decide (0 < t)).dedup).insertionSort (· ≤ ·)

theorem thresholdList_time : ComputableInPolyTime thresholdList ratListEnc ratListEnc := by
  unfold thresholdList
  have h := (filter (rat_lt' (const 0) id')).comp (cons' (const 1) id')
  exact insertionSortWithInput (dedup h) (rat_le' (fst _ _).snd' (snd _ _))

def adjacent (a : ℚ) (l : List ℚ) : List (ℚ × ℚ) :=
  (l.zip (a::l)).map fun p => (p.1,p.1-p.2)

abbrev thresholdEnc := encList (encProd encRat encRat)

theorem adjacent_time : ComputableInPolyTime (fun z : ℚ × List ℚ => adjacent z.1 z.2)
    (encProd encRat ratListEnc) thresholdEnc := by
  unfold adjacent
  exact (map ((fst _ _).prod (rat_sub' (fst _ _) (snd _ _)))).comp
    ((zip encRat encRat).comp ((snd _ _).prod ((ComputableInPolyTime.cons encRat).comp id')))

def thresholdPairs (ys : List ℚ) : List (ℚ × ℚ) := adjacent 0 (thresholdList ys)

theorem thresholdPairs_time : ComputableInPolyTime thresholdPairs ratListEnc thresholdEnc :=
  adjacent_time.comp ((const 0).prod thresholdList_time)

@[simp] theorem adjacent_nil (a : ℚ) : adjacent a [] = [] := rfl
@[simp] theorem adjacent_cons (a b : ℚ) (l : List ℚ) :
    adjacent a (b::l) = (b,b-a)::adjacent b l := rfl

theorem adjacent_keys (a : ℚ) (l : List ℚ) :
    (adjacent a l).map Prod.fst = l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem thresholdList_mem {ys : List ℚ} {t : ℚ} :
    t ∈ thresholdList ys ↔ (t = 1 ∨ t ∈ ys) ∧ 0 < t := by
  simp only [thresholdList,List.mem_insertionSort,List.mem_dedup,List.mem_filter,
    List.mem_cons,decide_eq_true_eq]

theorem thresholdList_nodup (ys : List ℚ) : (thresholdList ys).Nodup := by
  unfold thresholdList
  exact (List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_dedup _)

private theorem pairwise_lt {l : List ℚ} (hl : l.Pairwise (· ≤ ·)) (hn : l.Nodup) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl ⊢
    rw [List.nodup_cons] at hn
    exact ⟨fun b hb => lt_of_le_of_ne (hl.1 b hb) (fun h => hn.1 (h ▸ hb)),ih hl.2 hn.2⟩

theorem thresholdList_strict (ys : List ℚ) :
    (thresholdList ys).Pairwise (· < ·) := by
  apply pairwise_lt _ (thresholdList_nodup ys)
  exact List.pairwise_insertionSort _ _

theorem thresholdList_length (ys : List ℚ) : (thresholdList ys).length ≤ ys.length+1 := by
  unfold thresholdList
  rw [List.length_insertionSort]
  exact ((List.dedup_sublist _).length_le).trans ((List.filter_sublist).length_le)

theorem thresholdPairs_length (ys : List ℚ) : (thresholdPairs ys).length ≤ ys.length+1 := by
  have h := congrArg List.length (adjacent_keys 0 (thresholdList ys))
  simp only [List.length_map] at h
  exact h.le.trans (thresholdList_length ys)

theorem thresholdPairs_keys (ys : List ℚ) : (thresholdPairs ys).map Prod.fst = thresholdList ys :=
  adjacent_keys _ _

theorem adjacent_nonneg {a : ℚ} {l : List ℚ}
    (h : ∀ t ∈ l, a ≤ t) (hs : l.Pairwise (· < ·)) :
    ∀ p ∈ adjacent a l, 0 ≤ p.2 := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    intro p hp
    rw [adjacent_cons,List.mem_cons] at hp
    rcases hp with rfl|hp
    · exact sub_nonneg.mpr (h b (by simp))
    · rw [List.pairwise_cons] at hs
      exact ih (fun t ht => (hs.1 t ht).le) hs.2 p hp

theorem thresholdPairs_nonneg (ys : List ℚ) : ∀ p ∈ thresholdPairs ys, 0 ≤ p.2 :=
  adjacent_nonneg (fun _ ht => (thresholdList_mem.mp ht).2.le) (thresholdList_strict ys)

/-- Relating the explicit sorted-list fold to the existing paper theorem's
threshold weights. This holds for *every* weighting function f, so it
preserves the full mixed supplement, not just its total mass. -/
theorem adjacent_sum_eq (Q : Finset ℚ) (f : ℚ → ℚ) (l : List ℚ)
    (a : ℚ) (fuel : ℕ) (hf : l.length ≤ fuel)
    (hl : l.Pairwise (· < ·)) (he : Q.filter (a < ·) = l.toFinset) :
    ((adjacent a l).map fun p => p.2*f p.1).sum =
      ∑ t ∈ Q, weights Q fuel a t * f t := by
  induction l generalizing a fuel with
  | nil =>
    cases fuel with
    | zero => simp [weights]
    | succ k =>
      have h : ¬ (Q.filter (a < ·)).Nonempty := by simp [he]
      simp [weights,h]
  | cons b l ih =>
    cases fuel with
    | zero => simp at hf
    | succ k =>
      have hb : b ∈ Q.filter (a < ·) := by rw [he]; simp
      obtain ⟨hbQ,hab⟩ := Finset.mem_filter.mp hb
      have hnon : (Q.filter (a < ·)).Nonempty := ⟨b,hb⟩
      rw [List.pairwise_cons] at hl
      have hmin : (Q.filter (a < ·)).min' hnon = b := by
        apply le_antisymm (Finset.min'_le _ _ hb)
        apply Finset.le_min' _ hnon _
        intro t ht
        rw [he] at ht
        rcases List.mem_cons.mp (List.mem_toFinset.mp ht) with rfl|ht
        · exact le_rfl
        · exact (hl.1 t ht).le
      have he' : Q.filter (b < ·) = l.toFinset := by
        ext t
        rw [Finset.mem_filter,List.mem_toFinset]
        constructor
        · intro ht
          have ht' : t ∈ Q.filter (a < ·) := Finset.mem_filter.mpr ⟨ht.1,hab.trans ht.2⟩
          rw [he] at ht'
          rcases List.mem_cons.mp (List.mem_toFinset.mp ht') with rfl|ht'
          · exact (lt_irrefl _ ht.2).elim
          · exact ht'
        · intro ht
          have ht' : t ∈ Q.filter (a < ·) := by rw [he]; simp [ht]
          exact ⟨(Finset.mem_filter.mp ht').1, hl.1 t ht⟩
      have hstep (t : ℚ) : weights Q (k+1) a t =
          (if b = t then b-a else 0)+weights Q k b t := by
        simp only [weights,dite_eq_left hnon,hmin]
      rw [adjacent_cons,List.map_cons,List.sum_cons,ih b k (by simpa using hf) hl.2 he']
      simp only [hstep,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
      rw [Finset.sum_ite_eq _ _ _]
      simp [hbQ]

/-- Every positive threshold has exactly the distribution weight
used by the existing approximation proof. -/
theorem thresholdPairs_sum {V : Type} [Fintype V] (y : V → ℚ) (vs : List V)
    (hv : ∀ v, v ∈ vs) (f : ℚ → ℚ) :
    ((thresholdPairs (vs.map y)).map fun p => p.2*f p.1).sum =
      ∑ t ∈ thresholdSet y, thresholdWeight y t * f t := by
  let Q := thresholdSet y
  let l := thresholdList (vs.map y)
  have he : Q.filter ((0:ℚ) < ·) = l.toFinset := by
    ext t
    simp [Q,l,thresholdSet,thresholdList_mem, List.mem_map, hv]
  have hf : l.length ≤ Q.card := by
    rw [← List.toFinset_card_of_nodup (thresholdList_nodup _), ← he]
    exact Finset.card_filter_le _ _
  exact adjacent_sum_eq Q f l 0 Q.card hf (thresholdList_strict _) he

#print axioms thresholdPairs_time
#print axioms thresholdPairs_sum

end PCTSP.RuntimeInputV9
