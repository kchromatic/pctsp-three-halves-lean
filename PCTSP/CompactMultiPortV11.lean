module

public import PCTSP.MultiPortDecodeV11
public import PCTSP.RuntimeMultiPortCapV11

@[expose] public section

/-! Compact variable-port graph. Only original contracted vertex centers
and prescribed leaves are live; noncap spoke labels are removed exactly.
The ambient powerset of vertices is not part of any computed input tape. -/
namespace PCTSP.CompactMultiPort
open Finset Model MultiPortV6
open Contraction (block Blocks Uncovered)
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

def livePorts (B : Finset (Finset V)) (p : Finset V → ℕ) : Finset (Vertex p) :=
  (univ.image (fun v => center p (block B v))) ∪ (B.image (center p)) ∪ leaves p B

def liveEdges (G : Graph (Finset V) E) (p : Finset V → ℕ) (B : Finset (Finset V)) : Finset (Edge G p) :=
  (univ : Finset (Ext G p)).image Sum.inl ∪ (B.sigma fun C => (univ : Finset (Fin (p C)))).image Sum.inr

theorem port_mem (B : Finset (Finset V)) (p : Finset V → ℕ) (v : V) (i : Fin (p (block B v))) :
    port p B (block B v) i ∈ livePorts B p := by
  by_cases h : block B v ∈ B
  · simp only [port,h,if_true]
    exact mem_union_right _ ((leaf_mem _ i).mpr h)
  · simp only [port,h,if_false]
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩))

variable (g : Graph V E) (B : Finset (Finset V)) (p : Finset V → ℕ)
local notation "G" => TwinStep.contract g B
local notation "H" => MultiPortV6.graph G p B
local notation "W" => livePorts B p
local notation "F" => liveEdges G p B

theorem live_ends :
    ∀ e ∈ F, (H).a e ∈ W ∧ (H).b e ∈ W := by
  intro e he
  cases e with
  | inl t =>
    obtain ⟨e,i,j⟩ := t
    exact ⟨port_mem B p (g.a e) i,port_mem B p (g.b e) j⟩
  | inr s =>
    have hs : s.1 ∈ B := by simpa [liveEdges] using he
    exact ⟨mem_union_right _ ((leaf_mem _ s.2).mpr hs),
      mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨s.1,hs,rfl⟩))⟩

def graph : Graph (↥W) (↥F) := Compact.restrict H _ _ (live_ends g B p)

theorem split_supported (z : E → ℚ) : ∀ e ∉ F, split G p B z e = 0 := by
  intro e he
  cases e with
  | inl t => exact (he (by simp [liveEdges])).elim
  | inr s =>
    have hs : s.1 ∉ B := fun h => he (by simp [liveEdges,h])
    simp [split,hs]

theorem terminals_live (Y : Finset V) (ht : ∀ C ∈ B, Disjoint Y C) :
    terms p (TwinStep.tags Y) B ⊆ W := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · obtain ⟨C,hC,rfl⟩ := mem_image.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
    have hh : Uncovered B v := fun A ha => disjoint_left.mp (ht A ha) hv
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨v,mem_univ _,by rw [TwinStep.fixed hh]⟩))
  · exact mem_union_right _ h

def splitVector (z : E → ℚ) (e : ↥F) : ℚ := split G p B z e.val
def markedVector (z c : E → ℚ) (e : ↥F) : ℚ := markedCost G p B z c e.val
def decoded (I : Finset (↥F)) : Finset E := projectParity G p (I.image Subtype.val)

theorem capped_fractional (Y : Finset V) (z : E → ℚ)
    (hb : Blocks B) (ht : ∀ C ∈ B, Disjoint Y C)
    (hz : EJ.Feas g Y z) (hp : ∀ C, 0 < p C)
    (hev : ∀ C ∈ B, Even (p C)) (hcap : ∀ C ∈ B, mass z (g.cut C) ≤ p C) :
    EJ.Feas (graph g B p) (Compact.terminals W (terms p (TwinStep.tags Y) B)) (splitVector g B p z) := by
  have cap : ∀ C ∈ B, mass z ((G).cut {C}) ≤ p C := by
    intro C hc
    rw [TwinStep.pull_cut,TwinStep.pull_block hb hc]
    exact hcap C hc
  exact Compact.fractional_restrict (live_ends g B p) (split_supported g B p z)
    (feasible hp (TwinStep.pull_feas ht hz) cap (TwinStep.tags_disjoint ht) hev)

theorem capped_from_compact (Y : Finset V) (z c : E → ℚ)
    (hb : Blocks B) (ht : ∀ C ∈ B, Disjoint Y C)
    (hz : EJ.Feas g Y z) (hp : ∀ C, 0 < p C)
    (hev : ∀ C ∈ B, Even (p C)) (hcap : ∀ C ∈ B, mass z (g.cut C) ≤ p C)
    (hc : ∀ e, 0 ≤ c e) {I : Finset (↥F)}
    (hi : Join (graph g B p) (Compact.terminals W (terms p (TwinStep.tags Y) B)) I)
    (hcost : cost (markedVector g B p z c) (ind I) ≤
      cost (markedVector g B p z c) (splitVector g B p z)) :
    Join G (TwinStep.tags Y) (decoded g B p I) ∧
      cost c (ind (decoded g B p I)) ≤ cost c z ∧
      ∀ C ∈ B, (decoded g B p I ∩ (G).cut {C}).card ≤ p C := by
  have hj := Compact.join_extend (live_ends g B p) (terminals_live B p Y ht) hi
  have he := Compact.join_cost_extend (markedCost G p B z c) I
  have hs := Compact.cost_restrict (markedCost G p B z c) _ (split_supported g B p z)
  have hc' : cost (markedCost G p B z c) (ind (I.image Subtype.val)) ≤
      cost (markedCost G p B z c) (split G p B z) := by
    rw [he, ← hs]
    exact hcost
  have cap : ∀ C ∈ B, mass z ((G).cut {C}) ≤ p C := by
    intro C hC
    rw [TwinStep.pull_cut,TwinStep.pull_block hb hC]
    exact hcap C hC
  exact capped_from_join hp hev (TwinStep.pull_feas ht hz) cap (TwinStep.tags_disjoint ht) hc hj hc'

#print axioms capped_fractional
#print axioms capped_from_compact
end PCTSP.CompactMultiPort
