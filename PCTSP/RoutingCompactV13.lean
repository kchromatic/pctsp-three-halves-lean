module

public import PCTSP.RoutingChoiceV13

@[expose] public section

/-! Compact every stored row by shortcutting repeated interior visits.
This bounds the size of the table independently of the iteration index. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}
variable {ps qs rs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}
variable {π : V → ℚ} {ρ δ : ℚ}
variable {j u m : V × V → ℕ} {a b x y : V} {e : V × V} {A X : Finset V}
variable {I B : Finset V} {h k : ℕ} {β : ℚ} {cities : List V}

open RuntimeOrdered (PartRoutes)

def arcs (a b : V) (mid : List V) := (a::mid).zip (mid ++ [b])

def uses (es : List (V × V)) : V × V → ℕ :=
  (es.map unitEdge).sum

theorem canonical (a b : V) (mid : List V) :
    Trace (pairs V) a b (a::mid) (uses (arcs a b mid)) := by
  induction mid generalizing a with
  | nil => simpa [arcs,uses] using directTrace a b
  | cons x mid ih =>
    simp only [arcs,List.cons_append,List.zip_cons_cons,uses,List.map_cons,List.sum_cons]
    exact .cons (.move (Or.inl ⟨rfl,rfl⟩)) (ih x)

theorem trace_cost (hd : Split.Metric d) {xs : List V}
    (p : Trace (pairs V) s t xs n) :
    travel d n = ((xs.zip (xs.tail ++ [t])).map (pairCost d)).sum ∧ xs.headD t = s := by
  induction p with
  | nil => simp [travel,cost,counts]
  | @cons a b c xs u v leg _ ih =>
    rw [travel_add,leg_travel hd leg,ih.1]
    constructor
    · rw [← ih.2]
      cases xs <;> simp [pairCost]
    · rfl

theorem track_cost (hd : Split.Metric d) {mid : List V}
    (p : Trace (pairs V) s t (s::mid) n) :
    travel d n = ((arcs s t mid).map (pairCost d)).sum := (trace_cost hd p).1

def segments (p : (V × V) × List V) := arcs p.1.1 p.1.2 p.2
def allArcs (ps : List (V × V)) (xs : Blocks V) :=
  (ps.zip xs).flatMap segments

theorem blocks_cost (hd : Split.Metric d) {xs : Blocks V} (p : PartRoutes ps xs W n) :
    travel d n = ((allArcs ps xs).map (pairCost d)).sum := by
  induction p with
  | nil => simp [allArcs,travel,cost,counts]
  | cons w _ ih =>
    rw [travel_add,track_cost hd w,ih]
    simp [allArcs,segments]

theorem blocks_length {xs : Blocks V} (p : PartRoutes ps xs W n) : xs.length = ps.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

def stops (p : (V × V) × List V) := p.1.1 :: p.1.2 :: p.2

theorem blocks_sites {xs : Blocks V} (p : PartRoutes ps xs W n) :
    ((ps.zip xs).flatMap stops).toFinset = W := by
  induction p with
  | nil => simp
  | cons w _ ih =>
    simp only [List.zip_cons_cons,List.flatMap_cons,List.toFinset_append,ih]
    simp [stops,visited,insert_comm]

theorem compact_tracks {xs : Blocks V} (p : PartRoutes ps xs W n) :
    PartRoutes ps (xs.map List.dedup) W (uses (allArcs ps (xs.map List.dedup))) := by
  induction p with
  | nil => simp [allArcs,uses]; exact .nil
  | @cons a b mid ps is X k m ht tail ih =>
    have h : visited (a::mid) b = visited (a::mid.dedup) b := by ext; simp [visited]
    rw [h]
    simp only [List.map_cons,allArcs,List.zip_cons_cons,List.flatMap_cons,uses,
      List.map_append,List.sum_append]
    exact .cons (canonical a b _) ih

def compact (z : Answer ps) : Answer ps :=
  ⟨z.sites,_,z.blocks.map List.dedup,compact_tracks z.tracks⟩

theorem compact_cost (hd : Split.Metric d) {xs : Blocks V} (p : PartRoutes ps xs W n) :
    travel d (uses (allArcs ps (xs.map List.dedup))) ≤ travel d n := by
  rw [blocks_cost hd (compact_tracks p)]
  induction p with
  | nil => simp [allArcs,travel,cost,counts]
  | @cons a b mid ps is X k m ht tail ih =>
    obtain ⟨j,hj,hc⟩ := shortcut hd ht ((List.dedup_sublist mid).cons_cons a)
    simp only [List.headD_cons,hd.self,zero_add] at hj hc
    rw [track_cost hd hj] at hc
    rw [travel_add]
    simp only [List.map_cons,allArcs,List.zip_cons_cons,List.flatMap_cons,List.map_append,
      List.sum_append]
    exact add_le_add hc ih

theorem compact_le (hd : Split.Metric d) (z : Answer ps) :
    score d π (compact z) ≤ score d π z :=
  add_le_add (compact_cost hd z.tracks) le_rfl

end PCTSP.RoutingReduction
