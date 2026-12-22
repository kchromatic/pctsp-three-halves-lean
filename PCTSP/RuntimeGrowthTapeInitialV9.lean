module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeGrowthTapeShapeV9

@[expose] public section

namespace PCTSP.RuntimeGrowthTape
open Finset Growth WTAP.Frontier.Flow PCTSP.RuntimeGraphOps
open ExecutableGrowthV8
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option quotPrecheck false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}

section Initial
variable {N M : ℕ} (v : V ≃ Fin N) (k : E ≃ Fin M)

def initialRoster (Q : Finset V) : List (Finset V) :=
  Q :: ((vertexOrder v).filter (fun a => decide (a ∉ Q))).map (fun a => ({a} : Finset V))

theorem initialRoster_nodup (Q : Finset V) : (initialRoster v Q).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro hm
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hm
    exact (of_decide_eq_true (List.mem_filter.mp ha).2) (he ▸ mem_singleton_self a)
  · apply List.Nodup.map
    · intro a b h
      simpa using h
    · apply List.Nodup.filter
      exact List.Nodup.map v.symm.injective (List.nodup_finRange N)

theorem initialRoster_finset (Q : Finset V) :
    (initialRoster v Q).toFinset = insert Q ((univ \ Q).image fun a => ({a} : Finset V)) := by
  ext C
  simp only [initialRoster,List.mem_toFinset,List.mem_cons,List.mem_map,List.mem_filter,
    vertexOrder_complete v,true_and,decide_eq_true_eq,mem_insert,mem_image,mem_sdiff,mem_univ]

variable (g Q flag c β) (base : Q.Nonempty) (hc : ∀ a, 0 ≤ c a) (hb : ∀ a, 0 ≤ β a)
local notation "s₀" => (ExecutableGrowthV8.State.initial g Q flag c β base hc hb).val.run

theorem initialRoster_parts : (initialRoster v Q).toFinset = (s₀).f.P :=
  initialRoster_finset v Q

theorem initialRoster_family : (initialRoster v Q).toFinset = (s₀).f.fam := by
  rw [initialRoster_parts (v := v) g Q flag c β base hc hb]
  change _ = (s₀).f.P.biUnion (fun A => {A})
  ext C
  simp

theorem initial_forest_empty : (s₀).f.D = ∅ :=
  (RecordedForest.initial g Q base).property

theorem single_mask (a : V) :
    single N (v a).val = mask v {a} := by
  unfold single
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_range]
  obtain ⟨b,hb⟩ := v.surjective (⟨i,by simpa using hj⟩ : Fin N)
  have he : (v b).val = i := congrArg Fin.val hb
  rw [← List.getD_eq_getElem _ false hj, ← he,mask_get]
  simp [Fin.val_inj,eq_comm]

theorem initial_indices :
    (List.range N).filter (fun i => !(mask v Q).getD i false) =
    ((vertexOrder v).filter (fun a => decide (a ∉ Q))).map (fun a => (v a).val) := by
  rw [show List.range N = (List.finRange N).map Fin.val by simp,
    List.filter_map,vertexOrder,List.filter_map,List.map_map]
  have eq : ((fun i => !(mask v Q).getD i false) ∘ Fin.val) =
      (fun a => decide (a ∉ Q)) ∘ v.symm := by
    funext j
    obtain ⟨a,rfl⟩ := v.surjective j
    change (!(mask v Q).getD (v a).val false) = decide (v.symm (v a) ∉ Q)
    rw [mask_get,v.symm_apply_apply]
    by_cases h : a ∈ Q <;> simp [h]
  rw [eq]
  congr 1
  funext j
  simp

theorem initial_packRow (C : Finset V) (hC : C ∈ initialRoster v Q) :
    packRow v (s₀) C = zeroRow (packInput v k g Q flag c β) (mask v C) := by
  have hp := (ExecutableGrowthV8.State.initial g Q flag c β base hc hb).property
  have h : C ∈ (s₀).f.P := by
    rw [← initialRoster_parts (v := v) g Q flag c β base hc hb,List.mem_toFinset]
    exact hC
  simp only [packRow,zeroRow,h,decide_true,hp,Profile.empty]
  simp [values,RuntimeActiveData.costList,n,packInput,List.ofFn_const]

theorem initial_pack :
    initial (packInput v k g Q flag c β) =
      packState v (s₀) (initialRoster v Q) [] false := by
  change ((zeroRow (packInput v k g Q flag c β) (mask v Q) ::
    ((List.range N).filter fun i => !(mask v Q).getD i false).map
      (fun i => zeroRow (packInput v k g Q flag c β) (single N i)),[]),false) = _
  rw [initial_indices (v := v) (Q := Q)]
  simp only [packState,initialRoster,List.map_cons,List.map_map,Function.comp_def]
  rw [initial_packRow (v := v) (k := k) g Q flag c β base hc hb Q (by simp [initialRoster])]
  congr 2
  apply congrArg (List.cons _)
  apply List.map_congr_left
  intro a ha
  rw [single_mask v a,initial_packRow (v := v) (k := k) g Q flag c β base hc hb {a}]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩)

end Initial

end PCTSP.RuntimeGrowthTape
