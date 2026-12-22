module

public import PCTSP.RealResult

@[expose] public section

/-!
# The 3/2 integrality theorem, with the optimization model expanded

Each label e is an undirected edge with ends a e and b e. Distinct labels
may have the same endpoints. The only route predicate used below is
Model.Walk: staying at v visits exactly {v} and has zero multiplicities;
prepending an edge inserts its starting vertex and increments exactly that
edge's multiplicity. Thus W and n describe one and the same closed walk.

All costs and penalties are rational inputs. All LP coordinates and the
final numerical comparison are real. In particular, the witness W,n is
chosen before the LP point x,y. This statement concerns the integrality
bound, not the running time of an implementation.
-/

namespace PCTSP.Statement
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype V] in
/-- Every instance admits the feasible point visiting only the root. -/
theorem root_point (a b : E → V) (r : V) :
    Model.RealFeasible ⟨a,b⟩ r (fun _ => 0) (fun v => if v = r then 1 else 0) := by
  refine ⟨fun _ => le_rfl, ?_, ?_, by simp, ?_⟩
  · intro v; split <;> norm_num
  · intro v; split <;> norm_num
  intro S hs v hv
  have : v ≠ r := fun h => hs (h ▸ hv)
  simp [this]

/-- Every closed walk gives a feasible real point of exactly the same cost. -/
theorem walk_point [DecidableEq E] (a b : E → V) (r : V) (c : E → ℚ) (π : V → ℚ)
    (W : Finset V) (n : E → ℕ) (hw : Model.Walk ⟨a,b⟩ r r W n) :
    Model.RealFeasible ⟨a,b⟩ r (fun e => n e) (fun v => if v ∈ W then 1 else 0) ∧
      Model.realLP c π (fun v => if v ∈ W then 1 else 0) (fun e => n e) =
        (∑ e, (c e : ℝ) * n e) + (∑ v, if v ∈ W then (0 : ℝ) else π v) := by
  have h := hw.tour.feasible
  refine ⟨⟨fun e => Nat.cast_nonneg _, ?_, ?_, by simp [hw.start], ?_⟩, ?_⟩
  · intro v; split <;> norm_num
  · intro v; split <;> norm_num
  · intro S hs v hv
    simpa only [Model.ind,Model.counts,mass,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sum,
      Rat.cast_natCast,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr (h.hcut S hs v hv)
  · unfold Model.realLP
    congr 1
    apply sum_congr rfl
    intro v _
    by_cases h : v ∈ W <;> simp [h]

/-- Unconditional upper bound on the gap of the rooted cut relaxation,
without abbreviations for connectivity, the cut constraints or the
objective functions. -/
theorem three_halves [DecidableEq E] (a b : E → V) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      ∃ e, (a e ∈ S ∧ b e ∉ S) ∨ (b e ∈ S ∧ a e ∉ S))
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ (W : Finset V) (n : E → ℕ), Model.Walk ⟨a,b⟩ r r W n ∧
      ∀ (x : E → ℝ) (y : V → ℝ), (∀ e, 0 ≤ x e) → (∀ v, 0 ≤ y v) →
       (∀ v, y v ≤ 1) → y r = 1 →
       (∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ ∑ e ∈
        univ.filter (fun e => (a e ∈ S ∧ b e ∉ S) ∨ (b e ∈ S ∧ a e ∉ S)), x e) →
       (∑ e, (c e : ℝ) * n e) + (∑ v, if v ∈ W then (0 : ℝ) else π v) ≤
          3/2 * ((∑ e, (c e : ℝ) * x e) + (∑ v, (1-y v)*(π v : ℝ))) := by
  have hh : Model.Connected (Graph.mk a b) := by
    intro S h h'
    obtain ⟨e,he⟩ := conn S h h'
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  obtain ⟨W,n,hw,hb⟩ := Model.pctsp_real _ r c π hh hc hp
  refine ⟨W,n,hw,?_⟩
  intro x y hx hy hy' hr hcuts
  simpa only [Model.realLP,Model.value,cost,Model.counts,Rat.cast_add,Rat.cast_sum,
    Rat.cast_mul,Rat.cast_natCast,apply_ite Rat.cast,Rat.cast_zero] using
    hb x y ⟨hx,hy,hy',hr,hcuts⟩

end PCTSP.Statement

