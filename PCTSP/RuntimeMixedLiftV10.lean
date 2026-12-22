module

public import PCTSP.RuntimeMixedLabelsV10

@[expose] public section

namespace PCTSP.RuntimeMixed
open Finset Model
attribute [local instance] Edges.prodType Edges.sumType
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

section Connected
variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (G : Graph A B) (k : ℕ)

theorem subdivide_connected (hc : Connected G) : Connected (Edges.subdivide G k) := by
  intro U hU hNU
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hnil
  have hsame (e : B) (i : ℕ) (hi : i ≤ k) :
      Edges.site G k e i ∈ U ↔ Edges.site G k e (i+1) ∈ U := by
    let j : Fin (k+1) := ⟨i,by omega⟩
    have he : (e,j) ∉ (Edges.subdivide G k).cut U := by simp [hnil]
    constructor
    · intro ha
      by_contra hb
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨ha,hb⟩⟩)
    · intro hb
      by_contra ha
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨hb,ha⟩⟩)
  have hconst (e : B) (i : ℕ) (hi : i ≤ k+1) :
      Edges.site G k e i ∈ U ↔ Sum.inl (G.a e) ∈ U := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hsame e i (by omega)).symm.trans (ih (by omega))
  have he (e : B) : Sum.inl (G.a e) ∈ U ↔ Sum.inl (G.b e) ∈ U := by
    have H := hconst e (k+1) le_rfl
    simpa [Edges.site] using H.symm
  have horig (e : B) : G.a e ∈ Edges.originals U ↔ G.b e ∈ Edges.originals U := by simpa using he e
  have hall : Edges.originals U = ∅ ∨ Edges.originals U = univ := by
    by_contra hn
    obtain ⟨e,he'⟩ := hc _ (Finset.nonempty_iff_ne_empty.mpr (fun z => hn (.inl z))) (fun z => hn (.inr z))
    simp only [Graph.cut,mem_filter,mem_univ,true_and] at he'
    have H := horig e
    tauto
  have hver (e : B) (i : Fin k) : Sum.inr (e,i) ∈ U ↔ Sum.inl (G.a e) ∈ U := by
    have H := hconst e (i.val+1) (by omega)
    simpa [Edges.site,i.isLt] using H
  rcases hall with hn|ha
  · obtain ⟨v,hv⟩ := hU
    cases v with
    | inl v => have H := Edges.mem_originals.mpr hv; simp [hn] at H
    | inr t => obtain ⟨e,i⟩ := t; have H := Edges.mem_originals.mpr ((hver e i).mp hv); simp [hn] at H
  · apply hNU
    ext v
    simp only [mem_univ,iff_true]
    cases v with
    | inl v => exact Edges.mem_originals.mp (ha.symm ▸ mem_univ v)
    | inr t => obtain ⟨e,i⟩ := t; exact (hver e i).mpr (Edges.mem_originals.mp (ha.symm ▸ mem_univ (G.a e)))
end Connected

variable (k : ℕ) (p : Input) (h : InputValid p)
local notation "g" => RuntimeInputV9.typedGraph p.1 h.base
local notation "r" => RuntimeInputV9.typedRoot p.1 h.base
local notation "c" => RuntimeInputV9.typedCost p.1
local notation "π" => RuntimeInputV9.typedPrize p.1
local notation "a" => edgePrize p
local notation "gg" => RuntimeInputV9.typedGraph (split k p) (split_valid k p h)
local notation "rr" => RuntimeInputV9.typedRoot (split k p) (split_valid k p h)
local notation "cc" => RuntimeInputV9.typedCost (split k p)
local notation "pp" => RuntimeInputV9.typedPrize (split k p)
local notation "v" => vLabel k p
local notation "e" => eLabel k p

theorem split_connected (conn : Connected g) : Connected gg :=
  connected_transport v e (label_a k p h) (label_b k p h) (subdivide_connected g k conn)

theorem split_lift {x : E p → ℚ} {y : V p → ℚ} {q : E p → ℚ} (f : Edges.MixedLP g r x y q) :
    Feasible gg rr ((fun t : newE k p => x t.1) ∘ (e).symm) (Edges.height k q y ∘ (v).symm) := by
  rw [← label_root k p h]
  exact feasible_transport v e (label_a k p h) (label_b k p h) (Edges.subdivision_feasible f k)

theorem split_lp (hk : 0 < k) (x : E p → ℚ) (y : V p → ℚ) (q : E p → ℚ) :
    lp cc pp (Edges.height k q y ∘ (v).symm) ((fun t : newE k p => x t.1) ∘ (e).symm) = Edges.mixedValue c a π x y q := by
  rw [lp_transport v e (Edges.splitCost k c) (Edges.splitPenalty k a π) cc pp
    (label_cost k p) (label_prize k p)]
  exact Edges.subdivision_lp hk c a π

theorem split_tour {W : Finset (Fin (RuntimeInputV9.n (split k p)))}
    {z : Fin (RuntimeInputV9.m (split k p)) → ℕ} (ht : Tour gg rr W z) :
    Tour (Edges.subdivide g k) (.inl r) (W.map (v).symm.toEmbedding) (z ∘ e) := by
  apply tour_transport_back v e (label_a k p h) (label_b k p h)
  simpa only [label_root k p h] using ht

theorem split_value (W : Finset (Fin (RuntimeInputV9.n (split k p))))
    (z : Fin (RuntimeInputV9.m (split k p)) → ℕ) :
    value (Edges.splitCost k c) (Edges.splitPenalty k a π) (W.map (v).symm.toEmbedding) (z ∘ e) = value cc pp W z :=
  value_transport v e (Edges.splitCost k c) (Edges.splitPenalty k a π) cc pp
    (label_cost k p) (label_prize k p) W z

end PCTSP.RuntimeMixed
