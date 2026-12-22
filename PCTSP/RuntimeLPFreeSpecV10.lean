module

public import PCTSP.RuntimeLPFreeV10

@[expose] public section

namespace PCTSP.RuntimeLPFree
open Finset Model Model.PointwiseV7 WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Turing.MultiTapeTM RuntimeGraphOps
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

/-- The sole optimization interface for manuscript Algorithm 1. Its
output is an inclusion-minimal join no dearer than every fractional join
for the actual reduced lengths, tolls, and active regions. The forest
condition is sufficient for free interiors (as in the second growth).
No input-dependent primal LP point is supplied to this function. -/
def OptimizerCorrect (opt : Optimizer) : Prop :=
  ∀ {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
      {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (k : E ≃ Fin M)
      (T : Finset V) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
      {R : Finset V} (f : Growth.Forest g R),
    Even T.card → regions.toFinset ⊆ f.fam →
    (∀ C ∈ regions.toFinset, Disjoint C R) →
    (∀ C ∈ regions.toFinset, Disjoint T C) →
    (∀ e ∈ f.D, l e = 0) → (∀ e, 0 ≤ l e) →
    (∀ C ∈ regions.toFinset, 0 ≤ w C) → regions.Nodup →
    (∃ z, EJ.Feas g T z) →
    ∃ J, opt (RuntimeDirection.pack g v k T f.D regions l w) = (true,mask k J) ∧
      Join g T J ∧ Minimal g T J ∧
      ∀ z, EJ.Feas g T z → Model.score g l regions.toFinset w J ≤
        Interpolation.energy g l regions.toFinset w z

variable (p : Input) (h : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "c" => RuntimeInputV9.typedCost p
local notation "π" => RuntimeInputV9.typedPrize p
local notation "v" => Equiv.refl V
local notation "k" => Equiv.refl E

/-- Pointwise proof with arbitrary first budget: the supplied LP point is
used only to establish a bound. The actual optimizer input and route are
independent of this point. It also exposes the selected join's uniform
optimality against all fractional competitors. -/
theorem runBudgeted_point {opt : Optimizer} (hc : OptimizerCorrect opt)
    (conn : Connected g) {x : E → ℚ} {y β : V → ℚ}
    (fxy : Feasible g r x y) (hβ : ∀ a, 0 ≤ β a) :
    ∃ (a : Assembly g r c π β) (route : ExecutableEulerV8.Route V E),
      RuntimeStrictBudget.RouteOutput p h (runBudgeted opt (p,List.ofFn β)) a.W a.output route ∧
      Best g a.T (fun e => c e - Second.load g a.grow.active a.grow.dur e)
        a.grow.active a.grow.dur a.J ∧
      value c π a.W a.output ≤ 3/2*cost c x + ∑ j,
        if j ∈ a.K then 4*(1-y j)*β j
        else (1-y j/4)*π j-2*y j*β j := by
  obtain ⟨K,T,B,tree,q,d,u,hd,hpre,hregions,hreg,hfrozen,hparts,hu,ho,h₁⟩ :=
    RuntimePreprocess.prepare_correct_typed_aux p h conn fxy hβ
  let regions := RuntimePreprocess.activeList q.u.run q.rs
  let frozen := RuntimePreprocess.frozenList q.u.run q.rs
  let parts := RuntimePreprocess.partsList q.u.run q.rs
  let log := q.ls.map (RuntimeScan.packMerge v k)
  let grow := d.second
  let U := grow.active
  let l := fun e => c e - Second.load g U grow.dur e
  let z := fun e => x e/2+u e
  have hz : EJ.Feas g T z := supplement_feasible tree fxy u hu ho
  have hU : U ⊆ d.f.fam := filter_subset _ _
  have hpos : ∀ S ∈ U, 0 < grow.dur S := fun _ h => (mem_filter.mp h).2
  have hq : ∀ S ∈ U, Disjoint S K := fun S h => grow.outside S (hU h) (hpos S h)
  have ht : ∀ S ∈ U, Disjoint T S := fun S h => ((hq S h).mono_right tree.terminals).symm
  have hw : ∀ S ∈ U, 0 ≤ grow.dur S := fun S h => (hpos S h).le
  have hl : ∀ e, 0 ≤ l e := by
    intro e
    unfold l U
    rw [grow.load_active]
    exact sub_nonneg.mpr (grow.feasible e)
  have hl0 : ∀ e ∈ d.f.D, l e = 0 := by
    intro e he
    unfold l U
    rw [grow.load_active,grow.tight e he,sub_self]
  have hEven : Even T.card := Join.even (show Join g T B from tree.parity)
  obtain ⟨J,hraw,hj,hm,hcost⟩ := hc g v k T regions l grow.dur d.f hEven
    (by rw [hregions]; exact hU) (by rw [hregions]; exact hq) (by rw [hregions]; exact ht)
    hl0 hl (by rw [hregions]; exact hw) hreg ⟨z,hz⟩
  have hscan := RuntimePreprocess.second_scan g v k («r» := r) (B := B) q d hd J
  have hcost' : score g l U grow.dur J ≤ Interpolation.energy g l U grow.dur z := by
    rw [hregions] at hcost
    exact hcost z hz
  obtain ⟨a,route,haK,haT,haB,haJ,haU,haDur,hout,hvalid,hclosed,hvis,hcounts,_,_,hb⟩ :=
    RuntimeFinal.finish_bound g v k log frozen parts tree d hfrozen hparts hscan hj hm fxy u hu h₁ hcost'
  have hp : prepare (p,List.ofFn β) =
      (RuntimeDirection.pack g v k T d.f.D regions l grow.dur,
        (((netPack g v k,(v r).val),(log,(frozen.map (mask v),parts.map (mask v)))),
          (mask v K,mask k B))) := by
    rw [prepare_eq _ (true,(List.ofFn x,List.ofFn y))]
    rw [hpre]
    rfl
  have hrun : runBudgeted opt (p,List.ofFn β) =
      (true,(mask v a.W,(RuntimeEuler.packN k a.output,RuntimeEuler.packRoute v k route))) := by
    unfold runBudgeted finish
    rw [hp,hraw]
    exact congrArg (fun q => (true,q)) hout
  have hbest : Best g T l U grow.dur J := by
    refine ⟨hj,fun H hH => ?_⟩
    have hH' := Interpolation.admissible_ind hH
    have hz' : EJ.Feas g T (ind H) := ⟨fun e => (hH'.1 e).1,hH'.2⟩
    rw [hregions] at hcost
    exact hcost (ind H) hz'
  refine ⟨a,route,⟨hrun,hvalid,hclosed,hvis,hcounts⟩,?_,hb⟩
  rwa [haT,haJ,haU,haDur]

/-- Actual LP-free output of the baseline algorithm: the LP comparator is
arbitrary. -/
theorem run_point {opt : Optimizer} (hc : OptimizerCorrect opt)
    (conn : Connected g) {x : E → ℚ} {y : V → ℚ} (fxy : Feasible g r x y) :
    ∃ W n route, RuntimeStrictBudget.RouteOutput p h (run opt p) W n route ∧
      value c π W n ≤ 3/2*lp c π y x := by
  have hp := RuntimeInputV9.typedPrize_nonneg p h
  have hβ : ∀ a, 0 ≤ (3*π a/8) := fun a => by have := hp a; positivity
  obtain ⟨a,route,hout,_,hb⟩ := runBudgeted_point p h hc conn fxy hβ
  refine ⟨a.W,a.output,?_,?_,?_⟩
  · exact route
  · rwa [run,RuntimeInputV9.budget1_eq p h]
  · refine hb.trans ?_
    rw [lp,mul_add,mul_sum]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro w _
    have hn := mul_nonneg (sub_nonneg.mpr (fxy.hy1 w)) (hp w)
    split <;> linarith only [hn]

/-- Full semantic LP-free approximation for every feasible real LP point
and every feasible rooted closed walk, matching the manuscript statement. -/
theorem run_spec {opt : Optimizer} (hc : OptimizerCorrect opt) (conn : Connected g) :
    RuntimePipeline.Correct p h (run opt p) (3/2) := by
  obtain ⟨x,y,hxy,hopt⟩ := lp_real_min g r (RuntimeInputV9.typedCost_nonneg p h)
    (RuntimeInputV9.typedPrize_nonneg p h)
  obtain ⟨W,n,route,hout,hb⟩ := run_point p h hc conn hxy
  exact RuntimePipeline.correct_of_optimal p h (by norm_num) hopt hout hb

/-- The same encoded LP-free algorithm has both correctness and the
actual polynomial machine-time certificate, provided the exact
optimizer is supplied with its correctness and time certificates. -/
theorem uniform_three_halves {opt : Optimizer} (hc : OptimizerCorrect opt)
    (ht : ComputableInPolyTime opt RuntimeDirection.paramsEnc joinEnc) :
    ComputableInPolyTime (run opt) inputEnc outputEnc ∧
      ∀ (p : Input) (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h (run opt p) (3/2) :=
  ⟨run_time ht,fun p h => run_spec p h hc⟩

#print axioms runBudgeted_point
#print axioms uniform_three_halves
end PCTSP.RuntimeLPFree
