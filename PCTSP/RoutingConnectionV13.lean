module

public import PCTSP.RoutingSmallV13

@[expose] public section

/-! A direct comparison with rooted PCTSP for a cluster of prescribed
pairs. Only the marked cost of a walk joining their starts is charged. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}

variable (m : V × V → ℕ) (I : Finset V) (h : ℕ)
local notation "A₀" => paidEdges d I m h

def starts (ps : List (V × V)) := (ps.map Prod.fst).toFinset

theorem starts_card (ps : List (V × V)) : (starts ps).card ≤ ps.length := by
  simpa [starts] using (List.toFinset_card_le (l := ps.map Prod.fst))

theorem direct_chain (a b : V) (xs : List V) :
    ∃ k, Walk (pairs V) a b (insert a (insert b xs.toFinset)) k ∧
      travel d k = distance d (chain a xs b) := by
  induction xs generalizing a with
  | nil =>
    refine ⟨unitEdge (a,b),?_,?_⟩
    · exact Walk.one (Or.inl ⟨rfl,rfl⟩)
    · simp [travel_unit,distance,chain,pairCost]
  | cons u us ih =>
    obtain ⟨k,p,hk⟩ := ih u
    refine ⟨unitEdge (a,u) + k,?_,?_⟩
    · rw [List.toFinset_cons,insert_comm b u]
      exact Walk.step (e := (a,u)) (Or.inl ⟨rfl,rfl⟩) p
    · rw [travel_add,travel_unit,hk]
      rfl

theorem shortcut_starts (hd : Split.Metric d) (p : Walk (pairs V) s s W n)
    {B : Finset V} (hs : s ∈ B) (hB : B ⊆ W) (hI : B ⊆ I) :
    ∃ k, Walk (pairs V) s s B k ∧
      travel d k ≤ bill d A₀ n + B.card * (bill d univ m / (h+1 : ℚ)) := by
  obtain ⟨xs,hx,rfl⟩ := trace p
  let ys := (xs.filter fun u => decide (u ∈ B.erase s)).dedup
  have he : ys.toFinset = B.erase s := by
    ext u
    simp only [ys,List.mem_toFinset,List.mem_dedup,List.mem_filter,decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    intro hu
    have hm := hB (mem_erase.mp hu).2
    exact List.mem_toFinset.mp ((mem_insert.mp hm).resolve_left (mem_erase.mp hu).1)
  have hy : ys.Sublist xs := (List.dedup_sublist _).trans (List.filter_sublist)
  have hp := exact_reduction.mp (show Via (pairs V) s s ys (visited xs s) n from ⟨xs,hx,hy,rfl⟩)
  have first (u : V) (z : List V) (hu : u ∈ I) (hz : z.toFinset ⊆ I) :
      ∀ e ∈ chain u z s, e.1 ∈ I := by
    induction z generalizing u with
    | nil => simpa [chain]
    | cons a z ih =>
      rw [List.toFinset_cons,insert_subset_iff] at hz
      intro e hh
      rcases List.mem_cons.mp hh with rfl|hh
      · exact hu
      · exact ih _ hz.1 hz.2 _ hh
  have hr := distance_aux m I h hd hp
    (first _ _ (hI hs) (by rw [he]; exact (erase_subset _ _).trans hI))
  have hl : (cycle s ys).length = B.card := by
    have hn : ys.Nodup := List.nodup_dedup _
    rw [cycle,chain_length,← List.toFinset_card_of_nodup hn,he,card_erase_add_one hs]
  obtain ⟨k,hk,hv⟩ := direct_chain (d := d) s s ys
  rw [he,insert_idem,insert_erase hs] at hk
  rw [hl] at hr
  exact ⟨k,hk,hv.le.trans hr⟩

/-- Detour from the terminal cycle around every oriented prescribed walk,
closing it with its own direct pair edge. -/
theorem insert_walks (d : V → V → ℚ) {ps : List (V × V)}
    (p : Paths (pairs V) ps W n) {B : Finset V} {k : V × V → ℕ}
    (c : Walk (pairs V) s s B k) (hb : starts ps ⊆ B) :
    ∃ j, Walk (pairs V) s s (B ∪ W) j ∧
      travel d j = travel d k + travel d n + distance d ps := by
  induction p generalizing B k with
  | nil => exact ⟨k,by simpa using c,by simp [distance,travel,cost,counts]⟩
  | @cons a b X Y u v ps walk _ ih =>
    have ha : a ∈ B := hb (by simp [starts])
    have wa := orient walk
    have wb : Walk (pairs V) b a {b,a} (unitEdge (a,b)) := Walk.one (Or.inr ⟨rfl,rfl⟩)
    have hc := (c.rotate ha).append (wa.append wb)
    have hi : ({b,a} : Finset V) ⊆ X := by exact insert_subset (wa.finish) (singleton_subset_iff.mpr wa.start)
    rw [union_eq_left.mpr hi] at hc
    have cyc := hc.rotate (mem_union_left _ c.start)
    obtain ⟨j,hj,hv⟩ := ih cyc (by
      intro x hx'
      exact mem_union_left _ (hb (by simp only [starts,List.map_cons,List.toFinset_cons]; exact mem_insert_of_mem hx')))
    rw [union_assoc] at hj
    refine ⟨j,hj,?_⟩
    rw [hv,travel_add,travel_add,travel_add,travel_unit]
    simp only [distance,List.map_cons,List.sum_cons,pairCost]
    ring

theorem rooted_comparison (hd : Split.Metric d) {ps : List (V × V)}
    (p : Paths (pairs V) ps W n) {B : Finset V} {k : V × V → ℕ}
    (c : Walk (pairs V) s s B k) (hs : s ∈ starts ps) (hb : starts ps ⊆ B)
    (hi : starts ps ⊆ I) :
    ∃ j, Walk (pairs V) s s W j ∧
      travel d j ≤ travel d n + bill d A₀ k + bill d A₀ n +
        2*ps.length*(bill d univ m / (h+1:ℚ)) := by
  obtain ⟨z,hz,hcost⟩ := shortcut_starts m I h hd c hs hb hi
  obtain ⟨j,hj,cj⟩ := insert_walks d p hz (Subset.refl _)
  have hsw : starts ps ⊆ W := by
    clear hj cj hs hb hi hz hcost
    induction p with
    | nil => simp [starts]
    | @cons a b X Y u v ps walk _ ih =>
      rw [starts,List.map_cons,List.toFinset_cons,insert_subset_iff]
      exact ⟨mem_union_left _ (orient walk).start,ih.trans subset_union_right⟩
  rw [union_eq_right.mpr hsw] at hj
  have hdist := distance_aux m I h hd p (fun e he =>
    hi (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)))
  have ht := Nat.cast_le (α := ℚ) |>.mpr (starts_card ps)
  have hmul := mul_le_mul_of_nonneg_right ht (div_nonneg (bill_nonneg hd univ m)
    (show (0:ℚ) ≤ h+1 by positivity))
  exact ⟨j,hj,by linarith⟩

end PCTSP.RoutingReduction
