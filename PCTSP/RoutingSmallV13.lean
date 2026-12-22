module

public import PCTSP.RoutingLayersV13

@[expose] public section

/-! Small cuts pay for terminal distances. The estimate applies to a
separate test path too, so one can shortcut between different terminals
through the combined walk system and additional links. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}

variable (m : V × V → ℕ) (I : Finset V) (h : ℕ)
local notation "A₀" => paidEdges d I m h

theorem paid_cut {u : V} (hs : s ∈ I)
    (hu : (∑ e ∈ (pairs V).cut (ball d s u), m e) ≤ h) :
    (pairs V).cut (ball d s u) ⊆ A₀ := by
  intro e he
  exact mem_biUnion.mpr ⟨s,hs,mem_biUnion.mpr ⟨u,mem_univ _,by rwa [ite_eq_left hu]⟩⟩

theorem path_distance (hd : Split.Metric d) (hs : s ∈ I)
    (p : Walk (pairs V) s t W n) :
    d s t ≤ bill d A₀ n + bill d univ m / (h+1 : ℚ) := by
  let z := fun e => (if e ∈ A₀ then (n e : ℚ) else 0) + (m e : ℚ)/(h+1 : ℚ)
  have hz : ∀ e, 0 ≤ z e := fun e => add_nonneg
    (by split <;> positivity) (by positivity)
  have hcut : ∀ u, s ∈ ball d s u → t ∉ ball d s u →
      1 ≤ mass z ((pairs V).cut (ball d s u)) := by
    intro u hu ht
    let B := (pairs V).cut (ball d s u)
    change 1 ≤ ∑ e ∈ B, z e
    by_cases hsmall : (∑ e ∈ B, m e) ≤ h
    · have hpos : 1 ≤ ∑ e ∈ B, n e := (Ordered.reverse_walk p).cross _ ht s hu p.start
      refine le_trans (b := ∑ e ∈ B, (n e : ℚ)) (by exact_mod_cast hpos) ?_
      refine sum_le_sum fun e he => ?_
      have hem : e ∈ A₀ := paid_cut m I h hs hsmall he
      simp only [z,ite_eq_left hem]
      exact le_add_of_nonneg_right (by positivity)
    · have hpos : h+1 ≤ ∑ e ∈ B, m e := by omega
      refine le_trans (b := ∑ e ∈ B, (m e : ℚ)/(h+1:ℚ)) ?_ ?_
      · rw [← sum_div,le_div_iff₀ (by positivity),one_mul]
        exact_mod_cast hpos
      · exact sum_le_sum fun e _ => le_add_of_nonneg_left (by split <;> positivity)
  apply (ball_dual hd z hz hcut).trans_eq
  simp only [cost,z,mul_add,sum_add_distrib,mul_ite,mul_zero,bill,← mul_div_assoc,sum_div]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

def distance (d : V → V → ℚ) (ps : List (V × V)) := (ps.map (pairCost d)).sum

theorem distance_aux (hd : Split.Metric d) {ps : List (V × V)}
    (hp : Paths (pairs V) ps W n) (hs : ∀ e ∈ ps, e.1 ∈ I) :
    distance d ps ≤ bill d A₀ n + ps.length * (bill d univ m / (h+1 : ℚ)) := by
  induction hp with
  | nil => simp [distance,bill]
  | @cons a b X Y u v ps walk _ ih =>
    have hp := path_distance m I h hd (hs (a,b) (by simp)) (orient walk)
    have hq := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
    rw [bill_add]
    change pairCost d (a,b) + distance d ps ≤ _
    rw [List.length_cons,Nat.cast_succ,pairCost]
    linarith

/-- The small-cut bound of Li's Lemma A.2. There is no assignment
assumption about the pairs, and zero-length or repeated pairs are allowed. -/
theorem small_cut_bound (hd : Split.Metric d) {ps : List (V × V)}
    (hp : Paths (pairs V) ps W m) (hs : ∀ e ∈ ps, e.1 ∈ I) :
    distance d ps - (ps.length : ℚ)/(h+1) * bill d univ m ≤ bill d A₀ m := by
  have hh := distance_aux m I h hd hp hs
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith

end PCTSP.RoutingReduction
