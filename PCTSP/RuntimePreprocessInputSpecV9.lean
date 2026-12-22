module

public import PCTSP.RuntimePreprocessCorrectV9

@[expose] public section

namespace PCTSP.RuntimePreprocess
open Finset Model Model.PointwiseV7 WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps Growth Scan
open RuntimeInputV9
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable (p : Input) (h : Valid p)
local notation "gg" => typedGraph p h
local notation "rr" => typedRoot p h
local notation "cc" => typedCost p
local notation "pp" => typedPrize p
local notation "vv" => Equiv.refl (Fin (n p))
local notation "ee" => Equiv.refl (Fin (m p))

theorem inputPack_typed : InputPack gg vv ee p rr cc pp :=
  ⟨rawNet_netPack p h,rfl,rfl,rootMask_mask p h,costs_eq p h,budget2_eq p h⟩

theorem prepare_correct_typed_aux
    (conn : ∀ S : Finset (Fin (n p)), S.Nonempty → S ≠ univ → ((typedGraph p h).cut S).Nonempty)
    {x : Fin (m p) → ℚ} {y β : Fin (n p) → ℚ}
    (hxy : Feasible gg rr x y) (hβ : ∀ a, 0 ≤ β a) :
    ∃ (K T : Finset (Fin (n p))) (B : Finset (Fin (m p))) (tree : First.Trace gg rr cc β K T B)
      (q : RuntimeGrowthTape.Prefix gg K false cc (fun a => pp a / 4))
      (d : Finished gg K false cc (fun a => pp a / 4)) (u : Fin (m p) → ℚ),
      RuntimeGrowthTape.FinishedMatch q d ∧
      prepareWith RuntimeGrowthTape.full RuntimeSupplement.supplement
        (p,((true,(List.ofFn x,List.ofFn y)),List.ofFn β)) =
        RuntimePipeline.prepared gg vv ee tree d (activeList q.u.run q.rs)
          (frozenList q.u.run q.rs) (partsList q.u.run q.rs)
          (q.ls.map (RuntimeScan.packMerge vv ee)) x u ∧
      (activeList q.u.run q.rs).toFinset = d.second.active ∧
      (activeList q.u.run q.rs).Nodup ∧
      (∀ C, C ∈ frozenList q.u.run q.rs ↔ d.inactiveSet C) ∧
      (partsList q.u.run q.rs).toFinset = d.f.P ∧
      (∀ a, 0 ≤ u a) ∧
      (∀ S : Finset (Fin (n p)), rr ∉ S → oddCut T S →
        1 ≤ mass (fun a => x a/2+u a) ((typedGraph p h).cut S)) ∧
      (∑ a ∈ B,cc a) + cost cc u ≤ cost cc x +
        ∑ a, if a ∈ K then 4*(1-y a)*β a else -(2*y a*β a) :=
  prepare_correct_aux gg vv ee (inputPack_typed p h) conn
    (typedCost_nonneg p h) (typedPrize_nonneg p h) hβ hxy

theorem preprocess_correct_aux
    (conn : ∀ S : Finset (Fin (n p)), S.Nonempty → S ≠ univ → ((typedGraph p h).cut S).Nonempty) :
    ∃ (x : Fin (m p) → ℚ) (y : Fin (n p) → ℚ),
      Feasible gg rr x y ∧
      (∀ x' y', RealFeasible gg rr x' y' → (lp cc pp y x : ℝ) ≤ realLP cc pp y' x') ∧
      ∃ (K T : Finset (Fin (n p))) (B : Finset (Fin (m p)))
      (tree : First.Trace gg rr cc (fun a => 3*pp a/8) K T B)
      (q : RuntimeGrowthTape.Prefix gg K false cc (fun a => pp a / 4))
      (d : Finished gg K false cc (fun a => pp a / 4)) (u : Fin (m p) → ℚ),
      RuntimeGrowthTape.FinishedMatch q d ∧
      preprocess p =
        RuntimePipeline.prepared gg vv ee tree d (activeList q.u.run q.rs)
          (frozenList q.u.run q.rs) (partsList q.u.run q.rs)
          (q.ls.map (RuntimeScan.packMerge vv ee)) x u ∧
      (activeList q.u.run q.rs).toFinset = d.second.active ∧
      (activeList q.u.run q.rs).Nodup ∧
      (∀ C, C ∈ frozenList q.u.run q.rs ↔ d.inactiveSet C) ∧
      (partsList q.u.run q.rs).toFinset = d.f.P ∧
      (∀ a, 0 ≤ u a) ∧
      (∀ S : Finset (Fin (n p)), rr ∉ S → oddCut T S →
        1 ≤ mass (fun a => x a/2+u a) ((typedGraph p h).cut S)) ∧
      (∑ a ∈ B,cc a) + cost cc u ≤ cost cc x +
        ∑ a, if a ∈ K then 4*(1-y a)*(3*pp a/8) else -(2*y a*(3*pp a/8)) := by
  obtain ⟨x,y,hLP,hxy,hopt⟩ := solveLP_spec p h
  have hb : ∀ a, 0 ≤ (3*pp a/8) := fun a => by
    have := typedPrize_nonneg p h a
    positivity
  obtain ⟨K,T,B,tree,q,d,u,hmatch,heq,hr,hn,hfr,hpt,hu,ho,h₁⟩ :=
    prepare_correct_typed_aux p h conn hxy hb
  refine ⟨x,y,hxy,hopt,K,T,B,tree,q,d,u,hmatch,?_,hr,hn,hfr,hpt,hu,ho,h₁⟩
  rw [preprocess,preprocessWith,baselineInput,hLP,budget1_eq p h]
  exact heq

#print axioms prepare_correct_typed_aux
#print axioms preprocess_correct_aux
end PCTSP.RuntimePreprocess
