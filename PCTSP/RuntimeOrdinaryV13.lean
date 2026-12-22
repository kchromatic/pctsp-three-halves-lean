module

public import PCTSP.RuntimeProjectedStepV13
public import PCTSP.RuntimeThresholdNativeV12

@[expose] public section

/-! A concrete, polynomial-time ordinary join oracle, including graphs
that are disconnected but admit a fractional join. The implementation uses
the native threshold algorithm with an empty family, never the projected
algorithm that consumes the oracle. -/
namespace PCTSP.RuntimeProjected
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDirection (Params paramsEnc)
open ProjectedBoxV12
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

open RuntimeIntegerThreshold (upperInt upperInt_time)
open RuntimeThresholdNativeV12 (solve solve_correct solve_time)
open RuntimeHalfMarginV12 (standalone standalone_time standalone_spec)

def native (K : RuntimeJoinInput.KBound) : Oracle :=
  fun a => (standalone K upperInt solve a).2

theorem native_time (K : RuntimeJoinInput.KBound) : Timed (native K) :=
  (standalone_time K upperInt_time solve_time).snd'

open Finset Model
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (R : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "a₀" => RuntimeDirection.pack g v k T D R l w
local notation "U₀" => R.toFinset

def Linked (f : Oracle) (o : OrdinaryOracle g T) : Prop :=
  ∀ c : E → ℚ, (∀ e, 0 ≤ c e) →
    f (RuntimeDirection.pack g v k T D [] c (fun _ => 0)) = mask k (o.solve c)

/-- Even the tie choice is that of the native solver. -/
theorem native_linked (K : RuntimeJoinInput.KBound) (ht : Even T.card)
    (hne : ∃ z, EJ.Feas g T z) :
    ∃ o : OrdinaryOracle g T, Linked g v k T D (native K) o ∧
      ∀ c, (∀ e, 0 ≤ c e) → Model.Minimal g T (o.solve c) := by
  let input := fun c => RuntimeDirection.pack g v k T D [] c (fun _ => 0)
  let pick := fun c => RuntimeCompactJoin.unmask k (native K (input c))
  have hs (c : E → ℚ) (hc : ∀ e, 0 ≤ c e) :
      native K (input c) = mask k (pick c) ∧
      (Join g T (pick c) ∧ ∀ H, Join g T H → cost c (ind (pick c)) ≤ cost c (ind H)) ∧
      Model.Minimal g T (pick c) := by
    obtain ⟨J,hraw,hb,hm,_⟩ := standalone_spec K solve_correct g v k T D [] c (fun _ => 0)
      ht (by simp) (by simp [Contraction.FreeInterior]) (by simp) hc (by simp) (by simp) hne
    have h : native K (input c) = mask k J := congrArg Prod.snd hraw
    have hp : pick c = J := by rw [show pick c = RuntimeCompactJoin.unmask k (native K (input c)) from rfl,h,RuntimeCompactJoin.unmask_mask]
    rw [hp]
    exact ⟨h,⟨hb.1,fun H hH => by simpa [score] using hb.2 H hH⟩,hm⟩
  exact ⟨⟨pick,fun c hc => (hs c hc).2.1⟩,fun c hc => (hs c hc).1,fun c hc => (hs c hc).2.2⟩

end PCTSP.RuntimeProjected
