module

public import PCTSP.RuntimeCompactTapeBridgeV9
public import PCTSP.RuntimeCompactTapeTermV9

@[expose] public section

namespace PCTSP.RuntimeCompactTape
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ}
variable (g : Graph V E) (Y : Finset V) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
  (Bs : List (Finset V)) (c z : E → ℚ) (hn : Bs.Nodup) (hb : Contraction.Blocks Bs.toFinset)
local notation "p" => pack g Y v k Bs c z
local notation "B" => Bs.toFinset
local notation "H" => CompactTwins.graph g B
local notation "T" => Compact.terminals (CompactTwins.livePorts B) (Twins.terms (TwinStep.tags Y) B)
local notation "φ" => portEmb v Bs hb
local notation "G" => pushGraph H φ
local notation "U" => Finset.map φ T
local notation "lab" => edgeLab k Bs hn
local notation "cc" => CompactTwins.markedCost g B z c
local notation "zz" => CompactTwins.splitVector g B z

include hn hb in
theorem terminal_mask (ht : ∀ C ∈ B, Disjoint Y C) :
    terminals p = mask (Equiv.refl _) U := by
  apply terminal_mask_general g Y v k Bs c z hn ht
  · intro q hq
    exact portVal_block v Bs q.val.1 hq q.val.2
  · intro q u hq hu
    change portVal v Bs q.val = _
    rw [hq,portVal_free v Bs u hu]

include hn hb in
/-- The actual raw compiler returns the native join solver's exact input tape:
the compact graph embedded into the numeric port universe, with no change in
its edge labels, the surcharge vector, or fractional vector. -/
theorem compile_spec (ht : ∀ C ∈ B, Disjoint Y C) :
    compile p = RuntimeCompactJoin.input G U (Equiv.refl _) lab cc zz := by
  rw [compile_data g Y v k Bs c z hn hb,terminal_mask g Y v k Bs c z hn hb ht]
  rfl

include hn hb in
/-- The exact machine output, both its live copied-edge mask and parity
projection, satisfies the same domination contract as the compact rule. -/
theorem solveProjected_spec (ht : ∀ C ∈ B, Disjoint Y C) (hz : EJ.Feas g Y z)
    (hcap : ∀ C ∈ B, mass z (g.cut C) ≤ 2) (hc : ∀ e, 0 ≤ c e)
    (K : RuntimeJoinInput.KBound) :
    ∃ I : Finset (AE (E:=E) Bs), Join H T I ∧
      cost cc (ind I) ≤ cost cc zz ∧
      solveProjected K p = mask k (CompactTwins.decoded B I) := by
  have hn' := CompactTwins.markedCost_nonneg g B Y z c hb ht hz hcap hc
  have hf := CompactTwins.capped_fractional g B Y z hb ht hz hcap
  have hf' : EJ.Feas G U zz := feas_push H T φ zz hf
  have ht' : Even (U).card := RuntimeCompactJoin.feas_even G U zz hf'
  have hu : RuntimeCompactJoin.input G U (Equiv.refl _) lab cc zz =
      RuntimeJoinInput.packed G U ht' (Equiv.refl _) lab cc zz := by
    simp [RuntimeCompactJoin.input,RuntimeJoinInput.packed,RuntimeOddCut.asWTAP,encode]
  obtain ⟨I,hI,hj,hcost⟩ := RuntimeJoinInput.join_spec G U ht' (Equiv.refl _) lab K cc zz hn' hf'
  rw [← hu,← compile_spec g Y v k Bs c z hn hb ht] at hI
  refine ⟨I,join_pull H T φ I hj,hcost,?_⟩
  have hs : solve K p = mask lab I := hI
  unfold solveProjected
  rw [hs]
  exact parity_decode g Y v k Bs c z hn I

include hn hb in
/-- The projected raw mask is a contracted join satisfying exactly the
degree caps and linear-cost bound needed for the light-block restoration. -/
theorem solveProjected_capped (ht : ∀ C ∈ B, Disjoint Y C) (hz : EJ.Feas g Y z)
    (hcap : ∀ C ∈ B, mass z (g.cut C) ≤ 2) (hc : ∀ e, 0 ≤ c e)
    (K : RuntimeJoinInput.KBound) :
    ∃ Q : Finset E, solveProjected K p = mask k Q ∧
      Join (TwinStep.contract g B) (TwinStep.tags Y) Q ∧
      cost c (ind Q) ≤ cost c z ∧
      ∀ C ∈ B, (Q ∩ (TwinStep.contract g B).cut {C}).card ≤ 2 := by
  obtain ⟨I,hj,hcost,hm⟩ := solveProjected_spec g Y v k Bs c z hn hb ht hz hcap hc K
  exact ⟨CompactTwins.decoded B I,hm,
    CompactTwins.capped_from_compact g B Y z c hb ht hz hcap hc hj hcost⟩

#print axioms compile_spec
#print axioms solveProjected_spec
#print axioms solveProjected_capped
end PCTSP.RuntimeCompactTape
