module

public import Uniform.Frontier.Keep
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

@[expose] public section


/-!
Enumerate each positive endpoint once. No sorting convention is required
by the specification. A second scan finds the largest strictly smaller
endpoint, using zero if there is none.
-/
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw

def bounds (x : Prepared) (l : ℕ) :=
  ((weight x l :: amounts x l).filter (fun a => decide (0 < a))).dedup

def previous (points : List ℕ) (b : ℕ) :=
  (points.filter fun a => decide (a < b)).foldl max 0

def width (x : Prepared) (l b : ℕ) := b - previous (bounds x l) b

theorem unique (x : Prepared) (l : ℕ) : (bounds x l).Nodup := List.nodup_dedup _

theorem count (x : Prepared) (l : ℕ) : (bounds x l).length ≤ edges x + 1 := by
  refine (List.dedup_sublist _).length_le.trans ((List.length_filter_le _ _).trans ?_)
  simp [amounts]

variable (I : Input)

theorem bounds_mem (l : Fin I.l) (a : ℕ) :
    a ∈ bounds (prepare I.raw) l.val ↔ a ∈ (trimData I).ends l := by
  simp [bounds,weight_eq,amounts_eq,TrimData.ends,List.mem_ofFn]

theorem previous_eq (l : Fin I.l) (b : ℕ) :
    previous (bounds (prepare I.raw) l.val) b = (trimData I).previous l b := by
  suffices h : ∀ k, previous (bounds (prepare I.raw) l.val) b ≤ k ↔
      (trimData I).previous l b ≤ k from
    le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
  intro k
  let xs := (bounds (prepare I.raw) l.val).filter fun a => decide (a < b)
  change (0 :: xs).max (by simp) ≤ k ↔ _
  rw [List.max_le_iff,TrimData.previous,Finset.max'_le_iff]
  simp only [xs,List.mem_cons,List.mem_filter,bounds_mem,Finset.mem_insert,
    Finset.mem_filter,decide_eq_true_eq]

theorem width_eq (p : (trimData I).Label) :
    width (prepare I.raw) p.1.val p.2.val = (trimData I).width p := by
  rw [width,previous_eq,TrimData.width]

theorem width_pos (p : (trimData I).Label) : 0 < width (prepare I.raw) p.1.val p.2.val := by
  rw [width_eq,TrimData.width]
  apply Nat.sub_pos_of_lt
  unfold TrimData.previous
  rw [Finset.max'_lt_iff]
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact (Finset.mem_filter.mp p.2.property).2
  · exact (Finset.mem_filter.mp ha).2

#print axioms width_eq
#print axioms width_pos
end WTAP.Frontier.Trimming
