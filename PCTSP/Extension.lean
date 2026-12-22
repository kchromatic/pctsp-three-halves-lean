module

public import Mathlib.Data.Fintype.BigOperators
public import PCTSP.Closure
public import PCTSP.Edges

@[expose] public section

/-! Any estimate uniform over connected inputs extends to disconnected
graphs by adding unaffordable edges. This allows the mixed-prize
reduction to use the same theorem independently of connectivity. -/
namespace PCTSP.Model
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def enlarged (g : Graph V E) (r : V) : Graph V (E ⊕ V) :=
  ⟨Sum.elim g.a (fun _ => r),Sum.elim g.b id⟩

omit [DecidableEq E] in
lemma enlarged_connected (g : Graph V E) (r : V) : Connected (enlarged g r) := by
  intro S hs hn
  by_cases hr : r ∈ S
  · obtain ⟨v,hv⟩ := (show ∃ v, v ∉ S from by
      by_contra h; push_neg at h; exact hn (eq_univ_of_forall h))
    exact ⟨.inr v,mem_filter.mpr ⟨mem_univ _,.inl ⟨hr,hv⟩⟩⟩
  · obtain ⟨v,hv⟩ := hs
    exact ⟨.inr v,mem_filter.mpr ⟨mem_univ _,.inr ⟨hv,hr⟩⟩⟩

omit [DecidableEq E] in
lemma enlarged_cut {R : Type} [AddCommMonoid R] (g : Graph V E) (r : V)
    (x : E ⊕ V → R) (hx : ∀ v, x (.inr v) = 0) (S : Finset V) :
    ∑ e ∈ (enlarged g r).cut S, x e = ∑ e ∈ g.cut S, x (.inl e) := by
  rw [Graph.cut, sum_filter, Fintype.sum_sum_type]
  simp [Graph.cut, enlarged, hx]
  erw [← sum_filter]

omit [DecidableEq E] [DecidableEq V] in
lemma enlarged_value (c : E → ℚ) (b : ℚ) (x : E ⊕ V → ℚ) (hx : ∀ v, x (.inr v) = 0) :
    cost (Sum.elim c (fun _ => b)) x = cost c (fun e => x (.inl e)) := by
  simp [cost,Fintype.sum_sum_type,hx]

def OnConnected (α : ℚ) : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Graph A B) (o : A) (c : B → ℚ) (π : A → ℚ) (x : B → ℚ) (y : A → ℚ),
    Connected G → (∀ e, 0 ≤ c e) → (∀ v, 0 ≤ π v) → Feasible G o x y →
    ∃ W w, Tour G o W w ∧ value c π W w ≤ α * lp c π y x

theorem extend_bound {α : ℚ} (h : OnConnected α) : Edges.VertexBound α := by
  intro V E _ _ _ _ g r c π x y hc hp hy
  let b := max 0 (α * lp c π y x) + 1
  let c' : E ⊕ V → ℚ := Sum.elim c (fun _ => b)
  let x' : E ⊕ V → ℚ := Sum.elim x (fun _ => 0)
  have hc' : ∀ e, 0 ≤ c' e := by
    rintro (e|v)
    · exact hc e
    · exact add_nonneg (le_max_left _ _) (by norm_num)
  have hy' : Feasible (enlarged g r) r x' y := by
    refine ⟨?_,hy.hy0,hy.hy1,hy.hyr,?_⟩
    · rintro (e|v)
      · exact hy.hx e
      · exact le_rfl
    · intro S hr v hv
      unfold mass
      rw [enlarged_cut g r x' (fun _ => rfl)]
      exact hy.hcut S hr v hv
  obtain ⟨W,n,t,hv⟩ := h V _ _ r c' π x' y (enlarged_connected g r) hc' hp hy'
  have heq : lp c' π y x' = lp c π y x := by
    unfold lp; rw [enlarged_value c b x' (fun _ => rfl)]; rfl
  rw [heq] at hv
  have hn : ∀ v, n (.inr v) = 0 := by
    intro v
    by_contra hv'
    have h1 : (1:ℚ) ≤ counts n (.inr v) := by
      unfold counts; exact_mod_cast Nat.pos_of_ne_zero hv'
    have h2 : b ≤ cost c' (counts n) := by
      calc
        b = c' (.inr v) * 1 := (mul_one _).symm
        _ ≤ c' (.inr v) * counts n (.inr v) := mul_le_mul_of_nonneg_left h1 (hc' _)
        _ ≤ _ := single_le_sum (f := fun i => c' i * counts n i)
          (fun i _ => mul_nonneg (hc' i) (Nat.cast_nonneg _)) (mem_univ _)
    have h3 : 0 ≤ ∑ v, if v ∈ W then (0 : ℚ) else π v :=
      sum_nonneg fun v _ => by split <;> first | exact le_rfl | exact hp v
    unfold value at hv
    unfold b at h2
    linarith only [h2,h3,hv,le_max_right 0 (α * lp c π y x)]
  refine ⟨W,fun e => n (.inl e),⟨t.root,fun e he => t.supp (.inl e) he,?_,?_⟩,?_⟩
  · intro S hr v h1 h2
    rw [← enlarged_cut g r n hn]
    exact t.conn S hr v h1 h2
  · intro S
    rw [← enlarged_cut g r n hn]
    exact t.even S
  · unfold value at hv
    rw [enlarged_value c b (counts n) (by simp [counts,hn])] at hv
    exact hv

end PCTSP.Model
