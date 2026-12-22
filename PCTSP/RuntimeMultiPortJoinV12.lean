module

public import PCTSP.RuntimeMultiPortGraphV12
public import PCTSP.RuntimeMultiPortTerminalV12

@[expose] public section

namespace PCTSP.RuntimeMultiPortTape
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeMultiPortLabels (AV AE portVal edgeIndex portEmb edgeEmb)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ}
variable (g : Graph V E) (Y : Finset V) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (Bs : List (Finset V)) (c z : E → ℚ) (q : Finset V → ℕ)
variable (hn : Bs.Nodup) (hb : Contraction.Blocks Bs.toFinset)
local notation "raw" => (RuntimeCompactTape.pack g Y v k Bs c z,Bs.map fun C => (q C : ℚ))
local notation "B" => Bs.toFinset
local notation "G" => TwinStep.contract g B
local notation "W" => (2*(ne+1))
local notation "p" => (ports q Bs ne)
local notation "N" => (nv+(W+1)*Bs.length)
local notation "D" => (W*W*ne+W*Bs.length)
local notation "A" => CompactMultiPort.graph g B p
local notation "φ" => portEmb v Bs p W (ports_le Bs q) hb
local notation "ψ" => edgeEmb k Bs g p W (ports_le Bs q)
local notation "T" => Compact.terminals (CompactMultiPort.livePorts B p) (MultiPortV6.terms p (TwinStep.tags Y) B)
local notation "U" => Finset.map φ T
local notation "PG" => paddedGraph g Y v k Bs c z q hn hb
local notation "PX" => paddedSplit g Y v k Bs c z q
local notation "PC" => paddedMarked g Y v k Bs c z q
local notation "xx" => CompactMultiPort.splitVector g B p z
local notation "cc" => CompactMultiPort.markedVector g B p z c

theorem ports_positive (hq : ∀ C ∈ B, 0 < q C) : ∀ C, 0 < p C := by
  intro C
  by_cases h : C ∈ Bs
  · simpa [ports,h] using RuntimeMultiPortCap.positive (m:=ne) (hq C (List.mem_toFinset.mpr h))
  · simp [ports,h]

theorem ports_even (hq : ∀ C ∈ B, Even (q C)) : ∀ C ∈ B, Even (p C) := by
  intro C h
  simpa [ports,List.mem_toFinset.mp h] using RuntimeMultiPortCap.even (m:=ne) (hq C h)

include k in
theorem ports_cap (hz : ∀ e, z e ≤ 1) (hq : ∀ C ∈ B, mass z (g.cut C) ≤ q C) :
    ∀ C ∈ B, mass z (g.cut C) ≤ p C := by
  have he : Fintype.card E = ne := (Fintype.card_congr k).trans (Fintype.card_fin ne)
  intro C h
  simpa [ports,List.mem_toFinset.mp h,he] using RuntimeMultiPortCap.preserves_cap g z C (q C) hz (hq C h)

include hn hb in
/-- The actual native join on the padded tape projects to a valid join on the
compact variable-port graph. The only clipping is of quotas, to a sound polynomial width. -/
theorem native_join_live (ht : ∀ C ∈ B, Disjoint Y C) (hz : Interpolation.admissible g Y z)
    (hcap : ∀ C ∈ B, mass z (g.cut C) ≤ q C) (hq : ∀ C ∈ B, 0 < q C)
    (hev : ∀ C ∈ B, Even (q C)) (hc : ∀ e, 0 ≤ c e) (K : RuntimeJoinInput.KBound) :
    ∃ I : Finset (Fin D), RuntimeJoinInput.join K (compile raw) = mask (Equiv.refl _) I ∧
      Join A T (RuntimeEdgePadding.pull ψ I) ∧
      cost cc (ind (RuntimeEdgePadding.pull ψ I)) ≤ cost cc xx := by
  have hz' : EJ.Feas g Y z := ⟨fun e => (hz.1 e).1,hz.2⟩
  have hp := ports_positive Bs q (ne:=ne) hq
  have he := ports_even Bs q (ne:=ne) hev
  have hcp := ports_cap g k Bs z q (fun e => (hz.1 e).2) hcap
  have hf := CompactMultiPort.capped_fractional g B p Y z hb ht hz' hp he hcp
  have hcc : ∀ e, 0 ≤ cc e := by
    have hcp' : ∀ C ∈ B, mass z ((G).cut {C}) ≤ p C := by
      intro C hh
      rw [TwinStep.pull_cut,TwinStep.pull_block hb hh]
      exact hcp C hh
    intro e
    exact MultiPortV6.markedCost_nonneg hp (TwinStep.pull_feas ht hz') hcp' hc e.val
  have hf' := padded_feasible g Y v k Bs c z q hn hb hf
  have ht' := RuntimeCompactJoin.feas_even PG U PX hf'
  have hu : RuntimeCompactJoin.input PG U (Equiv.refl _) (Equiv.refl _) PC PX =
      RuntimeJoinInput.packed PG U ht' (Equiv.refl _) (Equiv.refl _) PC PX := by
    simp [RuntimeCompactJoin.input,RuntimeJoinInput.packed,RuntimeOddCut.asWTAP,encode]
  obtain ⟨I,hI,hj,hcost⟩ := RuntimeJoinInput.join_spec PG U ht' (Equiv.refl _) (Equiv.refl _) K PC PX
    (paddedMarked_nonneg g Y v k Bs c z q hn hb hcc) hf'
  rw [← hu, ← compile_spec_from_terminals g Y v k Bs c z q hn hb (terminal_mask g Y v k Bs c z q hn hb ht)] at hI
  exact ⟨I,hI,padded_join g Y v k Bs c z q hn hb I hcc hj hcost⟩

end PCTSP.RuntimeMultiPortTape
