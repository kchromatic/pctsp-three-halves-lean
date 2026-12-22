module

public import PCTSP.RuntimePreprocessSpecV9
public import PCTSP.RuntimePipelineSpecV9
public import PCTSP.RuntimeGrowthTapeLoopSpecV9
public import PCTSP.RuntimeSupplementHistoryV9

@[expose] public section

namespace PCTSP.RuntimePreprocess
open Finset Model Model.PointwiseV7 WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps Growth Scan
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (e : E ≃ Fin M)
variable {r : V} {c x : E → ℚ} {π β y : V → ℚ}

/-- The shared graph tape and its typed interpretation. -/
structure InputPack (p : Input) (r : V) (c : E → ℚ) (π : V → ℚ) : Prop where
  net : RuntimeInputV9.rawNet p = netPack g v e
  n : RuntimeInputV9.n p = N
  root : RuntimeInputV9.root p = (v r).val
  rootMask : RuntimeInputV9.rootMask p = mask v {r}
  costs : RuntimeInputV9.costs p = values e c
  second : RuntimeInputV9.secondBudget p = values v (fun a => π a/4)

variable {p : Input}
theorem firstInput_eq (hp : InputPack g v e p r c π) :
    firstInput p (values v β) = RuntimeGrowthTape.packInput v e g {r} true c β := by
  rw [firstInput,hp.net,hp.rootMask,hp.costs]
  rfl
theorem secondInput_eq (hp : InputPack g v e p r c π) (K : Finset V) :
    secondInput p (mask v K) = RuntimeGrowthTape.packInput v e g K false c (fun a => π a/4) := by
  rw [secondInput,hp.net,hp.costs,hp.second]
  rfl

theorem supplemented_values (x u : E → ℚ) :
    RuntimeInputV9.supplemented (values e x) (values e u) = values e (fun a => x a/2+u a) := by
  exact RuntimeInputV9.supplemented_ofFn _ _

/-- Pack the exact output from the two native growth computations and
native threshold supplement. The arbitrary budget parameter is retained
for both the baseline and strict-improvement branches. -/
theorem prepare_correct_aux (hp : InputPack g v e p r c π)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (hc : ∀ a, 0 ≤ c a) (hπ : ∀ a, 0 ≤ π a) (hβ : ∀ a, 0 ≤ β a)
    (hxy : Feasible g r x y) :
    ∃ (K T : Finset V) (B : Finset E) (tree : First.Trace g r c β K T B)
      (q : RuntimeGrowthTape.Prefix g K false c (fun a => π a / 4))
      (d : Finished g K false c (fun a => π a / 4)) (u : E → ℚ),
      RuntimeGrowthTape.FinishedMatch q d ∧
      prepareWith RuntimeGrowthTape.full RuntimeSupplement.supplement
        (p,((true,(values e x,values v y)),values v β)) =
        RuntimePipeline.prepared g v e tree d (activeList q.u.run q.rs)
          (frozenList q.u.run q.rs) (partsList q.u.run q.rs)
          (q.ls.map (RuntimeScan.packMerge v e)) x u ∧
      (activeList q.u.run q.rs).toFinset = d.second.active ∧
      (activeList q.u.run q.rs).Nodup ∧
      (∀ C, C ∈ frozenList q.u.run q.rs ↔ d.inactiveSet C) ∧
      (partsList q.u.run q.rs).toFinset = d.f.P ∧
      (∀ a, 0 ≤ u a) ∧
      (∀ S : Finset V, r ∉ S → oddCut T S →
        1 ≤ mass (fun a => x a/2+u a) (g.cut S)) ∧
      (∑ a ∈ B,c a) + cost c u ≤ cost c x +
        ∑ a, if a ∈ K then 4*(1-y a)*β a else -(2*y a*β a) := by
  obtain ⟨q1,d1,⟨he1,hg1,hpay1,hf1⟩,hs1⟩ :=
    RuntimeGrowthTape.full_refine (Q := {r}) (flag := true) v e conn (singleton_nonempty _) hc hβ
  let l1 := q1.ls.map (RuntimeScan.packMerge v e)
  obtain ⟨K,B,hK,pr,_⟩ := firstPrune_correct v e q1.u.run d1 q1.rs l1 true
    q1.fam hf1 hg1 he1 (q1.log_edge_iff v e)
  let T := K.filter fun a => Contraction.n g B {a} % 2 = 1
  obtain ⟨tree,hfam,_,_,_⟩ := firstTrace_of_pruned_full d1 pr
  have hist1 : RuntimeScan.MergeHistory g {r} q1.ls d1.f := by
    rw [hf1]; exact q1.history
  let u := fun a => (RuntimeSupplement.supplement (RuntimeSupplement.pack g v e l1 K T B y)).getD (e a).val 0
  have huvec : RuntimeSupplement.supplement (RuntimeSupplement.pack g v e l1 K T B y) = values e u := by
    rw [RuntimeSupplement.supplement_spec]
    congr 1
    funext a
    unfold u
    rw [RuntimeSupplement.supplement_spec, values_get]
  obtain ⟨hu,_,ho,h₁⟩ := RuntimeSupplement.valid_history g v e d1 hist1 pr tree hfam
    hxy.hx hxy.hy0 hxy.hy1 hxy.hyr hxy.hcut
  obtain ⟨q,d,⟨he,hg,hpay,hf⟩,hs2⟩ :=
    RuntimeGrowthTape.full_refine (Q := K) (flag := false) v e conn ⟨r,tree.root⟩ hc
      (fun a => div_nonneg (hπ a) (by norm_num : (0:ℚ)≤4))
  let l2 := q.ls.map (RuntimeScan.packMerge v e)
  have hk : firstPrune p (RuntimeGrowthTape.full (firstInput p (values v β))) = (mask v K,mask e B) := by
    rw [firstInput_eq g v e hp,hs1,firstPrune,hp.net,hp.rootMask,hp.n]
    exact hK
  have h2 : RuntimeGrowthTape.full (secondInput p (mask v K)) =
      RuntimeGrowthTape.packState v q.u.run q.rs l2 true := by
    rw [secondInput_eq g v e hp,hs2]
    rfl
  have hregions : (activeList q.u.run q.rs).toFinset = d.second.active := by
    ext C
    rw [List.mem_toFinset,second_active_mem q.u.run d q.rs q.fam hf hg]
  have hpart : (partsList q.u.run q.rs).toFinset = d.f.P := by
    ext C
    rw [List.mem_toFinset,second_parts_mem q.u.run d q.rs q.fam hf]
  have hlog1 : RuntimeGrowthTape.log (q1.encode v e true) = l1 := rfl
  have hlog2 : RuntimeGrowthTape.log (RuntimeGrowthTape.packState v q.u.run q.rs l2 true) = l2 := rfl
  refine ⟨K,T,B,tree,q,d,u,⟨he,hg,hpay,hf⟩,?_,hregions,activeList_nodup q.u.run q.rs q.nodup,
    second_frozen_mem q.u.run d q.rs q.fam hf hg he,hpart,hu,ho,h₁⟩
  unfold prepareWith
  dsimp only
  rw [hk]
  dsimp only
  rw [hp.net,terminals_mask,firstInput_eq g v e hp,hs1,hlog1,h2]
  change (true,(((mask v T,(forestMask (netPack g v e) (RuntimeGrowthTape.packState v q.u.run q.rs l2 true),
    (reduced (secondInput p (mask v K)) (RuntimeGrowthTape.packState v q.u.run q.rs l2 true),
     durations (RuntimeGrowthTape.packState v q.u.run q.rs l2 true)))),
    (netPack g v e,regions (RuntimeGrowthTape.packState v q.u.run q.rs l2 true))),
    RuntimeInputV9.supplemented (values e x) (RuntimeSupplement.supplement (RuntimeSupplement.pack g v e l1 K T B y))),
    (((netPack g v e,RuntimeInputV9.root p),(RuntimeGrowthTape.log (RuntimeGrowthTape.packState v q.u.run q.rs l2 true),
    (frozen (RuntimeGrowthTape.packState v q.u.run q.rs l2 true),parts (RuntimeGrowthTape.packState v q.u.run q.rs l2 true)))),
    (mask v K,mask e B))) = _
  rw [huvec,supplemented_values e, forestMask_pack v e q.u.run q.rs l2 true (q.log_edge_iff v e),
    ← hf,secondInput_eq g v e hp,second_reduced v e q.u.run d q.rs l2 true q.fam q.nodup hf hg,
    second_durations v q.u.run d q.rs l2 true hg,regions_pack,
    hp.root,hlog2,frozen_pack,parts_pack]
  rfl

#print axioms prepare_correct_aux
end PCTSP.RuntimePreprocess
