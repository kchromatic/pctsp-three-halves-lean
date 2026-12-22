module

public import PCTSP.RuntimeMultiPortJoinV12
public import PCTSP.RuntimeMultiPortParityV12
public import PCTSP.RuntimeQuotaDirectionV11

@[expose] public section

namespace PCTSP.RuntimeMultiPortTape
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeMultiPortLabels (AE edgeEmb)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ}
variable (g : Graph V E) (Y : Finset V) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (Bs : List (Finset V)) (c z : E → ℚ) (q : Finset V → ℕ)
variable (hn : Bs.Nodup) (hb : Contraction.Blocks Bs.toFinset)
local notation "raw" => (RuntimeCompactTape.pack g Y v k Bs c z,Bs.map fun C => (q C : ℚ))
local notation "B" => Bs.toFinset
local notation "G" => TwinStep.contract g B
local notation "W" => (2*(ne+1))
local notation "p" => (ports q Bs ne)
local notation "ψ" => edgeEmb k Bs g p W (ports_le Bs q)

include hn hb in
/-- The actual raw multiport solver gives a contracted join satisfying arbitrary
positive even quotas and the same linear objective domination as the supplied fractional vector. -/
theorem solve_capped (ht : ∀ C ∈ B, Disjoint Y C) (hz : Interpolation.admissible g Y z)
    (hcap : ∀ C ∈ B, mass z (g.cut C) ≤ q C) (hq : ∀ C ∈ B, 0 < q C)
    (hev : ∀ C ∈ B, Even (q C)) (hc : ∀ e, 0 ≤ c e) (K : RuntimeJoinInput.KBound) :
    ∃ Q : Finset E, solve K raw = mask k Q ∧ Join G (TwinStep.tags Y) Q ∧
      cost c (ind Q) ≤ cost c z ∧ ∀ C ∈ B, (Q ∩ (G).cut {C}).card ≤ q C := by
  obtain ⟨I,hI,hj,hcost⟩ := native_join_live g Y v k Bs c z q hn hb ht hz hcap hq hev hc K
  have hz' : EJ.Feas g Y z := ⟨fun e => (hz.1 e).1,hz.2⟩
  have hp := ports_positive Bs q (ne:=ne) hq
  have he := ports_even Bs q (ne:=ne) hev
  have hcp := ports_cap g k Bs z q (fun e => (hz.1 e).2) hcap
  let Q := CompactMultiPort.decoded g B p (RuntimeEdgePadding.pull ψ I)
  obtain ⟨hQ,hQc,hQcap⟩ := CompactMultiPort.capped_from_compact g B p Y z c hb ht hz' hp he hcp hc hj hcost
  refine ⟨Q,?_,hQ,hQc,fun C hC => (hQcap C hC).trans ?_⟩
  · unfold solve
    rw [hI]
    exact parity_decode g Y v k Bs c z q hn hb I
  · simpa [ports,List.mem_toFinset.mp hC] using RuntimeMultiPortCap.lower ne (q C)

/-- Removes the previous native capped-join contract premise. -/
theorem capCorrect (K : RuntimeJoinInput.KBound) : RuntimeQuotaDirection.CapCorrect g v k (solve K) := by
  intro Y Bs c z q hn hb ht hz hcap hq hev hc
  exact solve_capped g Y v k Bs c z q hn hb ht hz hcap hq hev hc K

#print axioms solve_capped
#print axioms capCorrect
end PCTSP.RuntimeMultiPortTape

namespace PCTSP.RuntimeQuotaDirection
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

def nativeRound (K : RuntimeJoinInput.KBound) := roundState (RuntimeMultiPortTape.solve K)

theorem nativeRound_time (K : RuntimeJoinInput.KBound) :
    ComputableInPolyTime (nativeRound K) inputEnc RuntimeInterpolation.stateEnc :=
  roundState_time (RuntimeMultiPortTape.solve_time K)

variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
variable (q : Finset V → ℕ) (z : E → ℚ)
local notation "U" => regions.toFinset
local notation "cap" => (fun C => (q C : ℚ))
local notation "p" => (pack g v k T D regions l w q, values k z)

theorem nativeRound_spec (K : RuntimeJoinInput.KBound)
    (htEven : Even T.card)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hacyc : ExecutableRestoreV8.Acyclic g D)
    (hfree : Contraction.FreeInterior g U (ExecutableRestoreV8.indicator D))
    (ht : ∀ C ∈ U, Disjoint T C)
    (hl0 : ∀ e ∈ D, l e = 0)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (hreg : regions.Nodup) (hz : EJ.Feas g T z)
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → q A ≤ q C)
    (hp : ∀ C ∈ U, 0 < q C) (hev : ∀ C ∈ U, Even (q C)) :
    ∃ steps J, nativeRound K p = ([],(true,mask k J)) ∧
      Quota.Execution g T l U w cap (TwinStep.clip z) steps J ∧
      Join g T J ∧ Minimal g T J ∧
      Quota.energy g l U w cap (ind J) ≤ Quota.energy g l U w cap z ∧
      steps ≤ regions.length+1 :=
  roundState_spec g v k T D regions l w q z htEven lam hacyc hfree ht hl0 hl hw vs es hv he hreg hz mono hp hev
    (RuntimeMultiPortTape.solve K) (RuntimeMultiPortTape.capCorrect g v k K)

#print axioms nativeRound_spec
#print axioms nativeRound_time
end PCTSP.RuntimeQuotaDirection
