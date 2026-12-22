module

public import PCTSP.Ordered
public import PCTSP.Threshold

@[expose] public section

/-! A finite layer bound for prescribed pairs, following the small-cut
estimate in Hong Li, arXiv:2606.18157v4, Appendix A.3. We use open balls
with radii taken from the vertex distances, avoiding any tie order. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}

def ball (d : V → V → ℚ) (s u : V) := univ.filter (fun v => d s v < d s u)

def paidEdges (d : V → V → ℚ) (I : Finset V) (m : V × V → ℕ) (h : ℕ) :=
  I.biUnion fun s => univ.biUnion fun u =>
    if (∑ e ∈ (pairs V).cut (ball d s u), m e) ≤ h then
      (pairs V).cut (ball d s u) else ∅

def bill (d : V → V → ℚ) (A : Finset (V × V)) (n : V × V → ℕ) :=
  ∑ e ∈ A, pairCost d e * (n e : ℚ)

theorem bill_all : bill d univ n = cost (pairCost d) (counts n) := rfl
theorem bill_nonneg (hd : Split.Metric d) (A : Finset (V × V)) (m : V × V → ℕ) :
    0 ≤ bill d A m := sum_nonneg fun _ _ => mul_nonneg (hd.nonneg _ _) (Nat.cast_nonneg _)
theorem bill_add (A : Finset (V × V)) (p q : V × V → ℕ) :
    bill d A (p+q) = bill d A p + bill d A q := by
  simp [bill,mul_add,sum_add_distrib]

/-- Every threshold in the normalized distance order is an actual ball. -/
private theorem threshold_ball {b r : ℚ} (hb : 0 < b) (hr : r ≤ 1) (hz : b = d s t) :
    ∃ u, (univ.filter fun v => min (d s v / b) 1 < r) = ball d s u := by
  let A := univ.filter (fun v => r*b ≤ d s v)
  have ht : t ∈ A := mem_filter.mpr ⟨mem_univ _,by
    rw [← hz]; simpa using mul_le_mul_of_nonneg_right hr hb.le⟩
  obtain ⟨u,hu,h⟩ := A.exists_min_image (d s) ⟨t,ht⟩
  have hu' := (mem_filter.mp hu).2
  refine ⟨u,?_⟩
  ext v
  simp only [ball,mem_filter,mem_univ,true_and,min_lt_iff,not_lt.mpr hr,or_false,div_lt_iff₀ hb]
  constructor
  · intro hv; exact hv.trans_le hu'
  · intro hv
    by_contra! h'
    exact hv.not_ge (h v (mem_filter.mpr ⟨mem_univ _,h'⟩))

private theorem layer_eq (Q : Finset ℚ) (w : ℚ → ℚ) (y : V → ℚ)
    (hy : ∀ v, (∑ r ∈ Q, if y v < r then w r else 0) = 1 - y v)
    (e : V × V) :
    (∑ r ∈ Q, if e ∈ (pairs V).cut (univ.filter fun v => y v < r) then w r else 0) =
      |y e.1 - y e.2| := by
  have eq (u v : V) (h : y u ≤ y v)
      (hpair : (e.1 = u ∧ e.2 = v) ∨ (e.2 = u ∧ e.1 = v)) :
      (∑ r ∈ Q, if e ∈ (pairs V).cut (univ.filter fun a => y a < r) then w r else 0) =
        y v - y u := by
    have hh : y v - y u = (1 - y u) - (1 - y v) := by ring
    rw [hh,← hy u,← hy v,← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [Graph.cut,pairs,mem_filter,mem_univ,true_and]
    rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      by_cases h₁ : y e.1 < r <;> by_cases h₂ : y e.2 < r <;> simp [h₁,h₂] <;> linarith
  rcases le_total (y e.1) (y e.2) with h|h
  · rw [eq _ _ h (Or.inl ⟨rfl,rfl⟩),abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [eq _ _ h (Or.inr ⟨rfl,rfl⟩),abs_of_nonneg (sub_nonneg.mpr h)]

/-- A nonnegative fractional vector crossing every ball from s up to t
has length at least d(s,t). No path decomposition of that vector is used. -/
theorem ball_dual (hd : Split.Metric d) (z : V × V → ℚ) (hz : ∀ e, 0 ≤ z e)
    (hcut : ∀ u, s ∈ ball d s u → t ∉ ball d s u →
      1 ≤ mass z ((pairs V).cut (ball d s u))) :
    d s t ≤ cost (pairCost d) z := by
  rcases (hd.nonneg s t).eq_or_lt with he|hb
  · rw [← he]
    exact sum_nonneg fun e _ => mul_nonneg (hd.nonneg _ _) (hz e)
  let b := d s t
  let y := fun v => min (d s v / b) 1
  obtain ⟨Q,w,hr,hw,_,hy⟩ := First.thresholds y
    (fun v => le_min (div_nonneg (hd.nonneg _ _) hb.le) zero_le_one) (fun v => min_le_right _ _)
  let S := fun r => univ.filter (fun v => y v < r)
  have hy₀ : y s = 0 := by simp [y,hd.self]
  have hy₁ : y t = 1 := by simp [y,b,hb.ne']
  have hlow : 1 ≤ ∑ r ∈ Q, w r * mass z ((pairs V).cut (S r)) := by
    calc
      1 = ∑ r ∈ Q, if y s < r then w r else 0 := by rw [hy,hy₀,sub_zero]
      _ ≤ _ := by
        refine sum_le_sum fun r h => ?_
        split
        · rename_i hsr
          obtain ⟨u,he⟩ := threshold_ball (s := s) (t := t) hb (hr r h) rfl
          change S r = ball d s u at he
          rw [he]
          exact le_mul_of_one_le_right (hw r) (hcut u (by rw [← he]; simp [S,hsr])
            (by rw [← he]; simp [S,hy₁,not_lt.mpr (hr r h)]))
        · exact mul_nonneg (hw r) (sum_nonneg fun e _ => hz e)
  have hlen (u v : V) : y u - y v ≤ d u v / b := by
    have h : d s u / b ≤ d s v / b + d u v / b := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by rw [hd.symm u v]; exact hd.tri _ _ _) hb.le
    have hn := div_nonneg (hd.nonneg u v) (show 0 ≤ b from hb.le)
    unfold y
    rcases le_total (d s v / b) 1 with h'|h'
    · rw [min_eq_left h']; linarith [min_le_left (d s u / b) 1]
    · rw [min_eq_right h']; linarith [min_le_right (d s u / b) 1]
  have he (e : V × V) : b * |y e.1 - y e.2| ≤ pairCost d e := by
    rw [mul_comm,← le_div_iff₀ (show 0 < b from hb)]
    exact abs_sub_le_iff.mpr ⟨hlen _ _,by rw [pairCost,hd.symm]; exact hlen _ _⟩
  have hsum : (∑ r ∈ Q, w r * mass z ((pairs V).cut (S r))) =
      ∑ e, |y e.1 - y e.2| * z e := by
    calc
      _ = ∑ r ∈ Q, ∑ e, (if e ∈ (pairs V).cut (S r) then w r else 0) * z e := by
        apply sum_congr rfl
        intro r _
        simp [mass,mul_sum,ite_mul]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun e _ => by rw [← sum_mul]; exact congrArg (· * z e) (layer_eq Q w y hy e)
  rw [hsum] at hlow
  apply (le_mul_of_one_le_right hb.le hlow).trans
  rw [mul_sum]
  exact sum_le_sum fun e _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (he e) (hz e)

end PCTSP.RoutingReduction
