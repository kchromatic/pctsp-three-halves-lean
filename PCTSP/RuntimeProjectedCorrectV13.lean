module

public import PCTSP.RuntimeProjectedDecodeSpecV13

@[expose] public section

/-! No fractional input, feasibility subroutine, or optimization theorem
is supplied by the caller. The only data used from the kernel bound are
uniform constants of the already verified ordinary solver. -/
namespace PCTSP.RuntimeProjected
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDirection (Params paramsEnc)
open ProjectedBoxV12
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

open RuntimeDiscountedOptimize (costScale costScale_pos score_on_grid withForest)
open TieBreaking
open Finset Model
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (R : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "a₀" => RuntimeDirection.pack g v k T D R l w
local notation "U₀" => R.toFinset

local notation "idx" => (fun e => Fin.val (k e))
local notation "ℓ₁" => TieBreaking.length D idx m (costScale a₀) l
local notation "w₁" => toll m (costScale a₀) w

/-- Raw masks agree with the value-only solution for any linked ordinary oracle. -/
theorem protected_spec {f : Oracle} {o : OrdinaryOracle g T} (link : Linked g v k T D f o)
    (vs : List V) (es : List E) (hv : ∀ u, u ∈ vs) (he : ∀ e, e ∈ es)
    (hr : R.Nodup) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U₀, 0 ≤ w C) :
    protectedSolve f a₀ =
      mask k (forestRun o D idx m (costScale a₀) l U₀ w vs es).1 := by
  have hw' : ∀ C ∈ U₀, 0 ≤ w₁ C := fun C hC => toll_nonneg (hw C hC) _ _
  have hv' := value_pack g v k T D R ℓ₁ w₁ link hr (length_nonneg hl _ _ _) hw'
    (integral_tolls g v k T D R l w)
  rw [protectedSolve,perturb_pack,hv',decode_pack g v k T D R l w vs es hv he]
  rfl

/-- Independent of connectivity. A fractional feasibility witness is used
only in the proof that the ordinary join calls have feasible instances. -/
theorem optimize_spec (K : RuntimeJoinInput.KBound) (htEven : Even T.card)
    (lam : ∀ A ∈ U₀, ∀ C ∈ U₀, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hf : Contraction.FreeInterior g U₀ l) (ht : ∀ C ∈ U₀, Disjoint T C)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U₀, 0 ≤ w C)
    (hr : R.Nodup) (hne : ∃ z, EJ.Feas g T z) :
    ∃ J, optimize (native K) a₀ = (true,mask k J) ∧
      Best g T l U₀ w J ∧ Model.Minimal g T J ∧
      ∀ z, EJ.Feas g T z → score g l U₀ w J ≤ Interpolation.energy g l U₀ w z := by
  let vs := RuntimeCopies.vs v
  let es := RuntimeCopies.es k
  have hv : ∀ u, u ∈ vs := RuntimeCopies.vs_complete v
  have he : ∀ e, e ∈ es := RuntimeCopies.es_complete k
  obtain ⟨F,hF,ha,h₀,hfree⟩ := RuntimeZeroForest.build_spec g v k R l vs es hv he lam hf
  let a := RuntimeDirection.pack g v k T F R l w
  have hpack : withForest a₀ = a := by
    change ((mask v T,(RuntimeZeroForest.build (RuntimeZeroForest.pack g v k R l),
      (values k l,R.map w))),(netPack g v k,R.map (mask v))) = _
    rw [hF]
    rfl
  obtain ⟨o,hlink,_⟩ := native_linked g v k T F K htEven hne
  have hgrid := fun J => score_on_grid g v k T F R l w J hl hw
  obtain ⟨hb,hm,_⟩ := forestRun_correct o F idx m (costScale a) l U₀ w vs es ha hv he
    (labels k F) (costScale_pos a) hgrid lam ht hl hw hfree h₀
  refine ⟨_,?_,hb,hm,fun z hz => TwinStep.best_le_fractional lam ht hf hl hw hb hz⟩
  rw [optimize,hpack]
  exact congrArg (fun M => (true,M)) (protected_spec g v k T F R l w hlink vs es hv he hr hl hw)

theorem standalone_exact (K : RuntimeJoinInput.KBound) : RuntimeStrong.Exact (optimize (native K)) := by
  intro V E _ _ _ _ n m g v k T D R l w ht hr hR conn hl hw _ hf
  obtain ⟨J,h,hb,hm,_⟩ := optimize_spec g v k T D R l w K ht
    (fun A hA C hC => (hR C hC).2.2 A hA) hf (fun C hC => (hR C hC).2.1)
    hl hw hr ⟨fun _ => 1,RuntimeStrong.connected_feasible g T conn ht⟩
  exact ⟨J,h,hb,hm⟩

theorem optimizer_correct (K : RuntimeJoinInput.KBound) :
    RuntimeLPFree.OptimizerCorrect (optimize (native K)) := by
  intro V E _ _ _ _ n m g v k T R l w B fr ht hfam hR hd hl₀ hl hw hr hne
  obtain ⟨J,h,hb,hm,hz⟩ := optimize_spec g v k T fr.D R l w K ht
    (fun A hA C hC => fr.laminar A (hfam hA) C (hfam hC)) (fr.free hfam hR hl₀) hd hl hw hr hne
  exact ⟨J,h,hb.1,hm,hz⟩

end PCTSP.RuntimeProjected
