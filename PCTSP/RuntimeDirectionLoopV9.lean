module

public import PCTSP.RuntimeDirectionSpecV9
public import PCTSP.RuntimeInterpolationV9

@[expose] public section

/-! Full native discounted join rounding, with no supplied mathematical
direction oracle. -/
namespace PCTSP.RuntimeDirection
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

def roundState (K : RuntimeJoinInput.KBound) (p : Input) : RuntimeInterpolation.State :=
  RuntimeInterpolation.solve (pick K) p

def round (K : RuntimeJoinInput.KBound) (p : Input) : Mask := (roundState K p).2.2

theorem roundState_time (K : RuntimeJoinInput.KBound) :
    ComputableInPolyTime (roundState K) inputEnc RuntimeInterpolation.stateEnc :=
  RuntimeInterpolation.solve_time auxEnc (pick_time K)

theorem round_time (K : RuntimeJoinInput.KBound) :
    ComputableInPolyTime (round K) inputEnc maskEnc :=
  (roundState_time K).snd'.snd'

section Spec
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
variable {R : Finset V} (f : Growth.Forest g R)
variable (htEven : Even T.card)
variable (hfam : regions.toFinset ⊆ f.fam) (hq : ∀ C ∈ regions.toFinset, Disjoint C R)
variable (ht : ∀ C ∈ regions.toFinset, Disjoint T C)
variable (hl0 : ∀ e ∈ f.D, l e = 0)
variable (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ regions.toFinset, 0 ≤ w C)
variable (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
variable (hreg : regions.Nodup) (K : RuntimeJoinInput.KBound)

local notation "a" => Prod.fst (pack g v k T f.D regions l w)

include htEven hfam hq ht hl0 hl hw hv he hreg in
theorem pick_correct : RuntimeInterpolation.PickCorrect g v k a regions T l w (pick K) := by
  intro z hz
  exact pick_spec g v k T regions l w z f htEven hfam hq ht hl0 hl hw vs es hv he hreg hz K

include htEven hfam hq ht hl0 hl hw hv he hreg in
theorem roundState_spec (z : E → ℚ) (hz : EJ.Feas g T z) :
    ∃ steps J, roundState K (pack g v k T f.D regions l w,values k z) = ([],(true,mask k J)) ∧
      DiscountedV6.ExactExecution g T l regions.toFinset w (TwinStep.clip z) steps J ∧
      Join g T J ∧ Minimal g T J ∧
      Model.score g l regions.toFinset w J ≤ Interpolation.energy g l regions.toFinset w z ∧
      steps ≤ regions.length+1 := by
  exact RuntimeInterpolation.solve_spec g v k a regions T l w (pick K)
    (pick_correct g v k T regions l w f htEven hfam hq ht hl0 hl hw vs es hv he hreg K) ht hw hl z hz

include htEven hfam hq ht hl0 hl hw hv he hreg in
theorem round_spec (z : E → ℚ) (hz : EJ.Feas g T z) :
    ∃ J, round K (pack g v k T f.D regions l w,values k z) = mask k J ∧
      Join g T J ∧ Minimal g T J ∧
      Model.score g l regions.toFinset w J ≤ Interpolation.energy g l regions.toFinset w z := by
  obtain ⟨steps,J,hout,_,hj,hm,hcost,_⟩ :=
    roundState_spec g v k T regions l w f htEven hfam hq ht hl0 hl hw vs es hv he hreg K z hz
  exact ⟨J,by simp [round,hout],hj,hm,hcost⟩

end Spec
#print axioms round_time
#print axioms roundState_spec
#print axioms round_spec
end PCTSP.RuntimeDirection
