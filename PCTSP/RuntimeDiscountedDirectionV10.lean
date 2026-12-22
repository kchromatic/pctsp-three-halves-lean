module

public import PCTSP.RuntimeDirectionLoopV9

@[expose] public section

/-! Native rounding for any laminar family and compatible zero-length forest,
not just the second-growth history. -/
namespace PCTSP.RuntimeDirection
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open Contraction (FreeInterior Blocks)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
variable (z : E → ℚ)
local notation "p" => (pack g v k T D regions l w,values k z)
local notation "U" => regions.toFinset
local notation "L" => Interpolation.low g U z
local notation "B" => TwinStep.tops L
local notation "H" => DiscountedV6.canonicalHeavy g U z
local notation "b" => Interpolation.tariff g l H w

theorem pick_general_spec
    (htEven : Even T.card)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hacyc : ExecutableRestoreV8.Acyclic g D)
    (hfreeAll : Contraction.FreeInterior g U (ExecutableRestoreV8.indicator D))
    (ht : ∀ C ∈ U, Disjoint T C)
    (hl0 : ∀ e ∈ D, l e = 0)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (hreg : regions.Nodup) (hz : Interpolation.admissible g T z)
    (K : RuntimeJoinInput.KBound) :
    ∃ J, pick K (pack g v k T D regions l w) (values k z) = mask k J ∧
      Interpolation.direction g T l U H w z J ∧ Minimal g T J := by
  have lu : L ⊆ U := filter_subset _ _
  have bl : B ⊆ L := filter_subset _ _
  have bu := bl.trans lu
  have hu : H ⊆ U := filter_subset _ _
  have hh : ∀ F ∈ H, ∀ A ∈ B, ¬ F ⊆ A :=
    fun F hF A hA h => (mem_filter.mp hF).2 ⟨A,hA,h⟩
  have cover : ∀ C ∈ U \ H, ∃ A ∈ B, C ⊆ A := by
    intro C hc
    obtain ⟨a,n⟩ := mem_sdiff.mp hc
    by_contra hn
    exact n (mem_filter.mpr ⟨a,hn⟩)
  have bu' : B ⊆ U \ H := fun A ha =>
    mem_sdiff.mpr ⟨bu ha,fun h => hh A h A ha (Subset.refl _)⟩
  have hB : Blocks B := TwinStep.tops_disjoint (fun A hA C hC => lam A (lu hA) C (lu hC))
  have bt : ∀ A ∈ B, Disjoint T A := fun A h => ht _ (bu h)
  have hb : ∀ e, 0 ≤ b e := TwinStep.tariff_nonneg hu hl hw
  have hz' : EJ.Feas g T z := ⟨fun e => (hz.1 e).1,hz.2⟩
  have cap : ∀ A ∈ B, mass z (g.cut A) ≤ 2 := fun A ha =>
    (mem_filter.mp (bl ha)).2
  let Bs := regions.filter (· ∈ B)
  have hBs : Bs.toFinset = B := blocks_toFinset g regions z
  obtain ⟨Q,hQmask,hQ,hcost,hdeg⟩ := RuntimeCompactTape.solveProjected_capped g T v k Bs b z
    (hreg.filter _) (by rwa [hBs]) (by rwa [hBs]) hz' (by rwa [hBs]) hb K
  rw [hBs] at hQ hdeg
  have lam' : ∀ A ∈ U \ H, ∀ C ∈ U \ H, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C :=
    fun A hA C hC => lam A (mem_sdiff.mp hA).1 C (mem_sdiff.mp hC).1
  have hfree : FreeInterior g (U \ H) (ExecutableRestoreV8.indicator D) :=
    fun C hC S hs hn => hfreeAll C (mem_sdiff.mp hC).1 S hs hn
  have hbzero : ∀ C ∈ B, ∀ e ∈ D, g.a e ∈ C → g.b e ∈ C → b e = 0 := by
    intro C hC e he h1 h2
    rw [Interpolation.tariff,hl0 e he,zero_add]
    apply sum_eq_zero
    intro F hF
    apply ite_eq_right
    intro hcross
    rcases (lam F (hu hF) C (bu hC)).resolve_left (hh F hF C hC) with h|h
    · exact (Contraction.mem_cut.mp hcross).elim (fun k => k.2 (h h2)) (fun k => k.2 (h h1))
    · exact (Contraction.mem_cut.mp hcross).elim (fun k => disjoint_left.mp h k.1 h1)
        (fun k => disjoint_left.mp h k.1 h2)
  obtain ⟨hG,hG',hinside⟩ := ExecutableRestoreV8.restore_spec hacyc vs es hv he regions hreg
    (fun C hC => List.mem_toFinset.mp (bu hC)) hB bu' (fun A ha => ht A (mem_sdiff.mp ha).1)
    hb lam' hfree hbzero hQ hdeg
  obtain ⟨J,hsub,hjmask,hj,hm⟩ := RuntimeRestore.restorePrune_spec g T htEven v k vs es hv he D Q Bs hG
  refine ⟨J,?_,⟨hj,hu,?_,?_,?_⟩,hm⟩
  · unfold pick
    rw [compactInput_pack g v k T D regions l w z hreg]
    change RuntimeRestore.restorePrune (((netPack g v k,mask k D),(Bs.map (mask v),
      RuntimeCompactTape.solveProjected K (RuntimeCompactTape.pack g T v k Bs b z))),mask v T) = _
    rw [hQmask]
    exact hjmask
  · intro C hc
    exact lt_of_not_ge fun h => (mem_filter.mp hc).2 (TwinStep.covered
      (mem_filter.mpr ⟨hu hc,h⟩))
  · intro C hc hn
    have hu' := mem_sdiff.mpr ⟨hc,hn⟩
    obtain ⟨A,hA,hCA⟩ := cover C hu'
    apply le_trans _ (hinside A hA C hu' hCA)
    rw [mass_ind,mass_ind]
    exact_mod_cast card_le_card (inter_subset_inter hsub (Subset.refl (g.cut C)))
  · apply le_trans _ (hG'.trans hcost)
    rw [cost_ind,cost_ind]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hb e)


/-- The uniform native interpolation contract for arbitrary laminar regions. -/
theorem roundState_general_spec
    (htEven : Even T.card)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hacyc : ExecutableRestoreV8.Acyclic g D)
    (hfree : FreeInterior g U (ExecutableRestoreV8.indicator D))
    (ht : ∀ C ∈ U, Disjoint T C)
    (hl0 : ∀ e ∈ D, l e = 0)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (hreg : regions.Nodup) (hz : EJ.Feas g T z) (K : RuntimeJoinInput.KBound) :
    ∃ steps J, roundState K p = ([],(true,mask k J)) ∧
      DiscountedV6.ExactExecution g T l U w (TwinStep.clip z) steps J ∧
      Join g T J ∧ Minimal g T J ∧
      Model.score g l U w J ≤ Interpolation.energy g l U w z ∧
      steps ≤ regions.length+1 := by
  have hp : RuntimeInterpolation.PickCorrect g v k (Prod.fst (pack g v k T D regions l w)) regions T l w (pick K) := by
    intro zz hzz
    exact pick_general_spec g v k T D regions l w zz htEven lam hacyc hfree ht hl0 hl hw vs es hv he hreg hzz K
  exact RuntimeInterpolation.solve_spec g v k (Prod.fst (pack g v k T D regions l w)) regions T l w (pick K) hp ht hw hl z hz

#print axioms pick_general_spec
#print axioms roundState_general_spec
end PCTSP.RuntimeDirection
