module

public import PCTSP.RuntimeRestoreV9
public import PCTSP.RuntimeGraphOpsSpecV9
public import PCTSP.RuntimePruneSpecV8

@[expose] public section

namespace PCTSP.RuntimeRestore
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (vs : List V) (es : List E) (hv : ∀ u, u ∈ vs) (he : ∀ e, e ∈ es)

theorem reachNet_eq : reachNet g v k = netPack g v k := rfl

include hv he

/-- Raw forest-side computation is the exact set certified in the typed
restoration proof, independent of edge/vertex enumeration order. -/
theorem edgeSide_mask (F : Finset E) (e : E) :
    edgeSide (netPack g v k) (mask k F) (k e).val =
      mask v (ExecutableRestoreV8.side g F e vs es) := by
  unfold edgeSide
  rw [netPack_record,netPack_n,maskErase_mask,singletonMask_mask,← reachNet_eq]
  exact reach_spec g v k _ _ vs es hv (fun f _ => he f)

theorem keepInterior_mask (F O : Finset E) (e : E) :
    keepInterior (netPack g v k,(mask k F,mask k O)) (k e).val =
      decide (e ∈ F.filter (fun f => (O ∩ g.cut (ExecutableRestoreV8.side g F f vs es)).card % 2 = 1)) := by
  unfold keepInterior
  dsimp only
  rw [mask_get,edgeSide_mask g v k vs es hv he,cutMask_mask,maskAnd_mask,maskCount_mask]
  simp [mem_filter]

theorem repairCore_mask (F O : Finset E) :
    repairCore (netPack g v k,(mask k F,mask k O)) =
      mask k (O ∪ F.filter (fun f =>
        (O ∩ g.cut (ExecutableRestoreV8.side g F f vs es)).card % 2 = 1)) := by
  unfold repairCore
  dsimp only
  simp only [mask_length]
  have h : (List.range m).map (keepInterior (netPack g v k,(mask k F,mask k O))) =
      mask k (F.filter (fun f =>
        (O ∩ g.cut (ExecutableRestoreV8.side g F f vs es)).card % 2 = 1)) := by
    unfold mask
    apply WTAP.Frontier.Codec.tabulate
    intro i
    obtain ⟨e,rfl⟩ := k.surjective i
    change keepInterior (netPack g v k,(mask k F,mask k O)) (k e).val =
      decide (k.symm (k e) ∈ F.filter (fun f =>
        (O ∩ g.cut (ExecutableRestoreV8.side g F f vs es)).card % 2 = 1))
    rw [k.symm_apply_apply]
    exact keepInterior_mask g v k vs es hv he F O e
  rw [h,maskOr_mask]


/-- Exact refinement of the actual block repair. No acyclicity hypothesis
is needed for refinement (it is needed for the repair's properties). -/
theorem block_mask (D x : Finset E) (C : Finset V) :
    repairBlock (netPack g v k,mask k D) (mask k x) (mask v C) =
      mask k (ExecutableRestoreV8.repairBlock g D C vs es x) := by
  unfold repairBlock
  dsimp only
  rw [internalMask_mask,maskAnd_mask,maskDiff_mask,repairCore_mask g v k vs es hv he]
  rfl

/-- Full loop refinement for a supplied list of maximal light blocks. -/
theorem restore_mask (D x : Finset E) (xs : List (Finset V)) :
    restore ((netPack g v k,mask k D),(xs.map (mask v),mask k x)) =
      mask k (ExecutableRestoreV8.scan g D vs es xs x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons C tail ih =>
    simp only [restore,List.map_cons,List.foldl_cons,block_mask g v k vs es hv he,ExecutableRestoreV8.scan]
    exact ih _

/-- Raw restoration agrees exactly with the typed deterministic lift
routine, so all of its mathematical guarantees transfer. -/
theorem restorePick_mask (D x : Finset E) (regions : List (Finset V))
    (B A : Finset (Finset V)) (T : Finset V) (c : E → ℚ) :
    restore ((netPack g v k,mask k D),((regions.filter (· ∈ B)).map (mask v),mask k x)) =
      mask k (ExecutableRestoreV8.restorePick g D vs es regions B A T c x) :=
  restore_mask g v k vs es hv he D x _

#print axioms restore_mask
end PCTSP.RuntimeRestore
