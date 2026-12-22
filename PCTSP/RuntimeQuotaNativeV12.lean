module

public import PCTSP.RuntimeQuotaHalfMarginV12
public import PCTSP.RuntimeMultiPortCorrectV12

@[expose] public section

/-! Fully instantiated exact native capped-quota optimizer. -/
namespace PCTSP.RuntimeQuotaThresholdV12
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
open RuntimeQuotaDirection (CapInput capInputEnc)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

def nativeOptimize (K : RuntimeJoinInput.KBound) (a : QParams) : Bool × Mask :=
  optimize (RuntimeMultiPortTape.solve K) a

theorem nativeOptimize_time (K : RuntimeJoinInput.KBound) :
    ComputableInPolyTime (nativeOptimize K) qParamsEnc RuntimeLPFree.joinEnc :=
  optimize_time (RuntimeMultiPortTape.solve_time K)

theorem nativeOptimize_spec {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (T : Finset V) (D₀ : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (q : Finset V → ℕ)
    (htEven : Even T.card)
    (lam : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hfree : Contraction.FreeInterior g regions.toFinset l)
    (ht : ∀ C ∈ regions.toFinset, Disjoint T C)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ regions.toFinset, 0 ≤ w C)
    (hreg : regions.Nodup) (hne : ∃ z, EJ.Feas g T z)
    (mono : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, C ⊆ A → q A ≤ q C)
    (hp : ∀ C ∈ regions.toFinset, 0 < q C) (hev : ∀ C ∈ regions.toFinset, Even (q C))
    (K : RuntimeJoinInput.KBound) :
    ∃ J, nativeOptimize K (RuntimeDirection.pack g v k T D₀ regions l w,regions.map (fun C => (q C : ℚ))) =
        (true,mask k J) ∧ Join g T J ∧ Minimal g T J ∧
      ∀ z, EJ.Feas g T z →
        Quota.energy g l regions.toFinset w (fun C => q C) (ind J) ≤
          Quota.energy g l regions.toFinset w (fun C => q C) z :=
  optimize_spec g v k T D₀ regions l w q htEven lam hfree ht hl hw hreg hne mono hp hev
    (RuntimeMultiPortTape.capCorrect g v k K)

#print axioms nativeOptimize_time
#print axioms nativeOptimize_spec
end PCTSP.RuntimeQuotaThresholdV12
