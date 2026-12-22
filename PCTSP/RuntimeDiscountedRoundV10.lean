module

public import PCTSP.RuntimeZeroForestSpecV10
public import PCTSP.NativeAssemblyV8

@[expose] public section

/-! Native stand-alone discounted rounding from the graph, laminar family,
lengths, tolls and fractional comparison point. No supplied free forest. -/
namespace PCTSP.RuntimeDiscountedRound
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
set_option maxHeartbeats 1500000

abbrev Input := (Net × Mask) × ((List Mask × List ℚ) × (List ℚ × List ℚ))
abbrev inputEnc := encProd (encProd netEnc maskEnc)
  (encProd (encProd (encList maskEnc) ratListEnc) (encProd ratListEnc ratListEnc))

def compile (p : Input) : RuntimeDirection.Input :=
  let D := RuntimeZeroForest.build (p.1.1,p.2.1)
  (((p.1.2,(D,(p.2.1.2,p.2.2.1))),(p.1.1,p.2.1.1)),p.2.2.2)

theorem compile_time : ComputableInPolyTime compile inputEnc RuntimeDirection.inputEnc := by
  let p := id' (encIn := inputEnc)
  have D := RuntimeZeroForest.build_time.comp (p.fst'.fst'.prod p.snd'.fst')
  exact ((p.fst'.snd'.prod (D.prod (p.snd'.fst'.snd'.prod p.snd'.snd'.fst'))).prod
    (p.fst'.fst'.prod p.snd'.fst'.fst')).prod p.snd'.snd'.snd'

def run (K : RuntimeJoinInput.KBound) (p : Input) : RuntimeInterpolation.State :=
  RuntimeDirection.roundState K (compile p)

theorem run_time (K : RuntimeJoinInput.KBound) :
    ComputableInPolyTime (run K) inputEnc RuntimeInterpolation.stateEnc :=
  (RuntimeDirection.roundState_time K).comp compile_time

section Semantics
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ) (z : E → ℚ)
local notation "U" => regions.toFinset

def pack : Input := ((netPack g v k,mask v T),((regions.map (mask v),values k l),(regions.map w,values k z)))

theorem run_spec (K : RuntimeJoinInput.KBound) (htEven : Even T.card)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hf : Contraction.FreeInterior g U l) (ht : ∀ C ∈ U, Disjoint T C)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (hreg : regions.Nodup) (hz : EJ.Feas g T z) :
    ∃ steps J, run K (pack g v k T regions l w z) = ([],(true,mask k J)) ∧
      DiscountedV6.ExactExecution g T l U w (TwinStep.clip z) steps J ∧
      Join g T J ∧ Minimal g T J ∧
      score g l U w J ≤ Interpolation.energy g l U w z ∧ steps ≤ regions.length+1 := by
  let vs := RuntimeZeroForest.enum v
  let es := RuntimeZeroForest.enum k
  have hv : ∀ a, a ∈ vs := RuntimeZeroForest.enum_complete v
  have he : ∀ e, e ∈ es := RuntimeZeroForest.enum_complete k
  obtain ⟨D,hpack,hacyc,hl0,hfree⟩ := RuntimeZeroForest.build_spec g v k regions l vs es hv he lam hf
  have hcompiled : compile (pack g v k T regions l w z) =
      (RuntimeDirection.pack g v k T D regions l w,values k z) := by
    change (((mask v T,(RuntimeZeroForest.build (RuntimeZeroForest.pack g v k regions l),
      (values k l,regions.map w))),(netPack g v k,regions.map (mask v))),values k z) = _
    rw [hpack]
    rfl
  unfold run
  rw [hcompiled]
  exact RuntimeDirection.roundState_general_spec g v k T D regions l w z htEven lam hacyc hfree ht hl0 hl hw vs es hv he hreg hz K
end Semantics

/-- A single choice of kernel works for every finite graph and every
laminar input: native machine time and exact semantic rounding, without
a supplied free forest. -/
theorem uniform_rounding : ∃ K : RuntimeJoinInput.KBound,
    ComputableInPolyTime (run K) inputEnc RuntimeInterpolation.stateEnc ∧
    ∀ {n m : ℕ} (g : Graph (Fin n) (Fin m))
      (T : Finset (Fin n)) (regions : List (Finset (Fin n)))
      (l : Fin m → ℚ) (w : Finset (Fin n) → ℚ) (z : Fin m → ℚ),
      Even T.card →
      (∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset,
        A ⊆ C ∨ C ⊆ A ∨ Disjoint A C) →
      Contraction.FreeInterior g regions.toFinset l →
      (∀ C ∈ regions.toFinset, Disjoint T C) →
      (∀ e, 0 ≤ l e) → (∀ C ∈ regions.toFinset, 0 ≤ w C) →
      regions.Nodup → EJ.Feas g T z →
      ∃ steps J, run K (pack g (Equiv.refl _) (Equiv.refl _) T regions l w z) =
        ([],(true,mask (Equiv.refl _) J)) ∧
        DiscountedV6.ExactExecution g T l regions.toFinset w (TwinStep.clip z) steps J ∧
        Join g T J ∧ Minimal g T J ∧
        score g l regions.toFinset w J ≤ Interpolation.energy g l regions.toFinset w z ∧
        steps ≤ regions.length+1 := by
  obtain ⟨K⟩ := NativeAssemblyV8.nativeKernelBound_exists
  refine ⟨K,run_time K,?_⟩
  intro n m g T regions l w z ht hlam hf hT hl hw hnod hz
  exact run_spec g (Equiv.refl _) (Equiv.refl _) T regions l w z K ht hlam hf hT hl hw hnod hz

#print axioms uniform_rounding

#print axioms run_time
#print axioms run_spec
end PCTSP.RuntimeDiscountedRound
