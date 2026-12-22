module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeJoinInputV8
public import PCTSP.RuntimeWalkSpecV8
public import PCTSP.RuntimePruneSpecV8

@[expose] public section

namespace PCTSP.RuntimeJoinInput
set_option maxHeartbeats 800000
open Finset WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open PCTSP.Model ActiveJoin
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (T : Finset V) (ht : Even T.card)
    (v : V ≃ Fin n) (k : E ≃ Fin m)

abbrev values (z : E → ℚ) := RuntimeActiveData.costList k z

def initial (z : E → ℚ) : ActiveJoin.Point E :=
  let p := start (values k z)
  (p.1,fun e => p.2.getD (k e).val 0)

omit [Fintype E] [DecidableEq E] in
theorem clipped_values (z : E → ℚ) :
    clipped (values k z) = List.ofFn (fun j => TwinStep.clip z (k.symm j)) := by
  simp [clipped,values,RuntimeActiveData.costList,List.map_ofFn,TwinStep.clip,Function.comp_def]

omit [Fintype E] [DecidableEq E] in
theorem initial_pos (z : E → ℚ) : 0 < (initial k z).1 := by
  change 0 < (WTAP.Frontier.scale (clipped (values k z)) : ℤ)
  exact_mod_cast (WTAP.Frontier.scale_spec (clipped (values k z))).1

omit [Fintype E] [DecidableEq E] in
theorem initial_norm (z : E → ℚ) : normalized (initial k z) = TwinStep.clip z := by
  funext e
  have hp := (WTAP.Frontier.scale_spec (clipped (values k z))).1
  have hn : (WTAP.Frontier.scale (clipped (values k z)) : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold normalized initial start
  simp only [Int.cast_natCast]
  rw [RuntimeActiveData.clearCosts,WTAP.Frontier.Active.clear_get]
  rw [mul_comm,mul_div_cancel_right₀ _ hn]
  rw [clipped_values]
  simp

omit [Fintype E] [DecidableEq E] in
theorem initial_bound (z : E → ℚ) :
    (initial k z).1.toNat ≤ 2^WTAP.Frontier.bits (clipped (values k z)) := by
  exact (WTAP.Frontier.scale_spec (clipped (values k z))).2.1

omit [Fintype E] [DecidableEq E] in
theorem initial_pack (z : E → ℚ) :
    RuntimeWalkSpec.packPoint k (initial k z) = start (values k z) := by
  apply Prod.ext
  · rfl
  · let p := start (values k z)
    have hlen : p.2.length = m := by simp [p,start,RuntimeActiveData.clearCosts,WTAP.Frontier.Active.clear,clipped_values]
    change (List.ofFn fun i : Fin m => p.2.getD (k (k.symm i)).val 0) = p.2
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj hj'
      simp only [List.getElem_ofFn,k.apply_symm_apply]
      exact List.getD_eq_getElem _ _ hj'

theorem initial_support (x : ActiveJoin.Point E) :
    RuntimeWalk.support (RuntimeWalkSpec.packPoint k x) =
      mask k (univ.filter fun e => 0 < x.2 e) := by
  simp [RuntimeWalk.support,RuntimeWalkSpec.packPoint,mask,List.map_ofFn,Function.comp_def]

def packed (c z : E → ℚ) : Input :=
  (RuntimePrune.static g T ht v k,(values k c,values k z))

theorem join_spec (K : KBound) (c z : E → ℚ) (hc : ∀ e, 0 ≤ c e)
    (hz : EJ.Feas g T z) :
    ∃ J : Finset E, join K (packed g T ht v k c z) = mask k J ∧
      Join g T J ∧ cost c (ind J) ≤ cost c z := by
  let x := initial k z
  let M := RuntimeKernel.lossBound K m
  let B := WTAP.Frontier.bits (clipped (values k z))
  let W := RuntimeKernel.lossWidth K m
  let f := ActiveJoin.fuel m B W
  have hpos : 0 < x.1 := initial_pos k z
  have hx : Valid g T x := valid_of_normalized hpos (by
    rw [initial_norm]; exact TwinStep.clip_admissible hz)
  have hf : M^(m+2)*x.1.toNat+1 ≤ 2^f :=
    sufficient_fuel _ _ _ _ _ (initial_bound k z) (RuntimeKernel.lossBound_width K m)
  have hm : Fintype.card E = m := (Fintype.card_congr k).trans (Fintype.card_fin m)
  let se := RuntimeOddCut.sep g T ht v k
  obtain ⟨a,ha,hr⟩ := RuntimeWalkSpec.native_matches g T ht v k K c f x hx hpos hf
  obtain ⟨b,hb,hgood⟩ := walk_spec (RuntimeOddCut.sep_spec g T ht v k)
    (RuntimeKernel.lossBound_pos K m) (RuntimeKernel.typed_kernel_spec K k.symm)
    (c := c) hx hpos (rs := []) (by simp) ((free_bound g []).trans_eq hm) (by simp [hm]) hf
  rw [ha] at hb
  have hba : a = b := Option.some.inj hb
  subst b
  obtain ⟨hvalid,hscale,_⟩ := hgood.visits_bound _ hgood.final_mem
  obtain ⟨hcov,hbin⟩ := terminal hvalid hscale hgood.tight hgood.full
  let H := univ.filter (fun e => 0 < a.point.2 e)
  let order := RuntimePrune.order k
  have hnodup : order.Nodup := by
    exact List.nodup_ofFn_ofInjective k.symm.injective
  have hcomplete : ∀ e, e ∈ order := fun e => List.mem_ofFn.mpr (k.symm.surjective e)
  obtain ⟨_,hjoin,hcost,_⟩ := JoinPrune.scan_join
    (cover_exact (RuntimeOddCut.sep_spec g T ht v k)) order hnodup hcomplete H hcov c hc
  refine ⟨(JoinPrune.scan (coverTest se) order H).1,?_,hjoin,?_⟩
  · have hparams : params K (packed g T ht v k c z) =
        RuntimeWalkSpec.params g T ht v k c M f := by
      simp [params,packed,RuntimePrune.static,RuntimeWalkSpec.params,M,f,B,W,values,encode]
    unfold join RuntimeWalk.nativeJoin
    rw [hparams]
    change RuntimePrune.prune (RuntimePrune.static g T ht v k,RuntimeWalk.support
      (RuntimeWalk.nativeWalk (RuntimeWalkSpec.params g T ht v k c M f,start (values k z))).1) = _
    rw [← initial_pack k z]
    change RuntimePrune.prune (_,RuntimeWalk.support
      (RuntimeWalk.nativeWalk (RuntimeWalkSpec.params g T ht v k c M f,RuntimeWalkSpec.packPoint k x)).1) = _
    rw [hr]
    change RuntimePrune.prune (_,RuntimeWalk.support (RuntimeWalkSpec.packPoint k a.point)) = _
    rw [initial_support,RuntimePrune.prune_mask]
  · have hc' : cost c (normalized x) ≤ cost c z := by
      rw [initial_norm]
      exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hc e)
    exact hcost.trans (hbin ▸ hgood.cost_le.trans hc')

#print axioms join_spec
end PCTSP.RuntimeJoinInput
