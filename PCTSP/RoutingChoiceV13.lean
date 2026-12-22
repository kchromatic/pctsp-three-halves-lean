module

public import PCTSP.RoutingTracksV13

@[expose] public section

/-! Terminal states, geographically restricted penalties and the selection
rule shared by both routing candidates. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}
variable {ps qs rs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}
variable {π : V → ℚ} {ρ δ : ℚ}

def fee (π : V → ℚ) (W : Finset V) := ∑ x, if x ∈ W then 0 else π x

def restrictTo (π : V → ℚ) (A : Finset V) (x : V) := if x ∈ A then π x else 0

theorem restrict_nn (hn : ∀ x, 0 ≤ π x) (A : Finset V) (x : V) : 0 ≤ restrictTo π A x := by
  simp only [restrictTo]; split; exact hn _; exact le_rfl

theorem fee_nn (hn : ∀ x, 0 ≤ π x) (W : Finset V) : 0 ≤ fee π W :=
  sum_nonneg fun x _ => by split; exact le_rfl; exact hn _

theorem fee_mono (hn : ∀ x, 0 ≤ π x) (h : W ⊆ Y) : fee π Y ≤ fee π W := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ W
  · simp [hx,h hx]
  simp only [hx,ite_false]
  split; exact hn _; exact le_rfl

theorem fee_split (hn : ∀ x, 0 ≤ π x) (A X Y : Finset V) :
    fee π (X ∪ Y) ≤ fee (restrictTo π A) X + fee (restrictTo π Aᶜ) Y := by
  unfold fee
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> by_cases ha : x ∈ A <;>
    simp [restrictTo,hx,hy,ha,hn]

theorem fee_partition {A X Y : Finset V} (hx : X ⊆ A) (hy : Disjoint Y A) :
    fee π (X ∪ Y) = fee (restrictTo π A) X + fee (restrictTo π Aᶜ) Y := by
  unfold fee
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases ha : x ∈ A
  · have hh : x ∉ Y := fun h => disjoint_left.mp hy h ha
    simp [restrictTo,ha,hh]
  · have hh : x ∉ X := fun h => ha (hx h)
    simp [restrictTo,ha,hh]

structure Answer (ps : List (V × V)) where
  sites : Finset V
  used : V × V → ℕ
  blocks : Blocks V
  tracks : RuntimeOrdered.PartRoutes ps blocks sites used

theorem Answer.ok (a : Answer ps) : Paths (pairs V) ps a.sites a.used := a.tracks.paths

theorem directTrace (a b : V) : Trace (pairs V) a b [a] (unitEdge (a,b)) := by
  simpa using Trace.cons (Leg.move (g := pairs V) (a := a) (b := b) (e := (a,b))
    (Or.inl ⟨rfl,rfl⟩)) (.nil b)

def score (d : V → V → ℚ) (π : V → ℚ) {ps : List (V × V)} (a : Answer ps) :=
  travel d a.used + fee π a.sites

def emptyAnswer : Answer ([] : List (V × V)) := ⟨∅,0,[],.nil⟩

def directAnswer : (ps : List (V × V)) → Answer ps
  | [] => emptyAnswer
  | (a,b)::ps =>
    let z := directAnswer ps
    ⟨{a,b} ∪ z.sites,unitEdge (a,b) + z.used,
      []::z.blocks,by
        have h : visited [a] b = {a,b} := by simp [visited,pair_comm]
        rw [← h]
        exact .cons (directTrace a b) z.tracks⟩

theorem direct_travel (ps : List (V × V)) :
    travel d (directAnswer ps).used = distance d ps := by
  induction ps with
  | nil => simp [directAnswer,emptyAnswer,travel,cost,counts,distance]
  | cons a ps ih =>
    obtain ⟨s,t⟩ := a
    simp only [directAnswer,travel_add,travel_unit,ih]
    rfl

theorem paths_append (a : Paths (pairs V) ps W n) (b : Paths (pairs V) qs Y v) :
    Paths (pairs V) (ps ++ qs) (W ∪ Y) (n+v) := by
  induction a with
  | nil => simpa
  | cons w _ ih =>
    rw [union_assoc,add_assoc]
    exact .cons w ih

def combine (h : ps.Perm (qs ++ rs)) (a : Answer qs) (b : Answer rs) : Answer ps :=
  ⟨a.sites ∪ b.sites,a.used + b.used,reorder ps (qs ++ rs) (a.blocks ++ b.blocks),
    reorder_spec h (blocks_append a.tracks b.tracks)⟩

theorem combine_le (hn : ∀ x, 0 ≤ π x) (A : Finset V) (h : ps.Perm (qs ++ rs))
    (a : Answer qs) (b : Answer rs) :
    score d π (combine h a b) ≤ score d (restrictTo π A) a + score d (restrictTo π Aᶜ) b := by
  simp only [score,combine,travel_add]
  linarith [fee_split hn A a.sites b.sites]

def cheaper (d : V → V → ℚ) (π : V → ℚ) (a b : Answer ps) : Answer ps :=
  if score d π a ≤ score d π b then a else b

theorem cheaper_score (a b : Answer ps) :
    score d π (cheaper d π a b) = min (score d π a) (score d π b) := by
  unfold cheaper
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (not_le.mp ‹_›).le).symm

def best (d : V → V → ℚ) (π : V → ℚ) (a : Answer ps) (xs : List (Answer ps)) :=
  xs.foldr (cheaper d π) a

theorem best_le (a b : Answer ps) (xs : List (Answer ps)) (hb : b = a ∨ b ∈ xs) :
    score d π (best d π a xs) ≤ score d π b := by
  induction xs with
  | nil => simp at hb; subst b; exact le_rfl
  | cons x xs ih =>
    change score d π (cheaper d π x (best d π a xs)) ≤ _
    rw [cheaper_score]
    by_cases h : b = x
    · subst b; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by simpa [h] using hb))

def words {α : Type} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k+1 => [] :: xs.flatMap (fun x => (words xs k).map (x :: ·))

theorem mem_words {α : Type} {xs : List α} (hall : ∀ x, x ∈ xs)
    {ys : List α} {k : ℕ} (h : ys.length ≤ k) : ys ∈ words xs k := by
  induction k generalizing ys with
  | zero => simp at h; simp [h,words]
  | succ k ih =>
    cases ys with
    | nil => simp [words]
    | cons x ys =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,hall x,
        List.mem_map.mpr ⟨ys,ih (by simpa using h),rfl⟩⟩)

end PCTSP.RoutingReduction
