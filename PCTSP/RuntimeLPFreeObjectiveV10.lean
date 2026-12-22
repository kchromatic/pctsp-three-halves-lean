module

public import PCTSP.RuntimeLPFreeReferenceV10
public import PCTSP.RuntimeLPFreeStrictV10
public import PCTSP.RuntimeDiscountedOptimizeV10

@[expose] public section

/-! Connect the implemented reduced-cost score directly to the original
cost-minus-discount formula of the manuscript. -/
namespace PCTSP.RuntimeLPFree
open Finset Model Model.PointwiseV7 WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Turing.MultiTapeTM RuntimeGraphOps Transfer
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

section Formula
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Objective in original costs, granting the full discount exactly once
when a join crosses the cut of an active region. -/
def originalObjective (g : Graph V E) (c : E → ℚ) (U : Finset (Finset V))
    (d : Finset V → ℚ) (J : Finset E) : ℚ :=
  cost c (ind J) - ∑ S ∈ U, if (J ∩ g.cut S).Nonempty then 2*d S else 0

/-- This identity does not require the tolls to be nonnegative; even
crossing parity is the only condition needed for the single discount. -/
theorem score_eq_original (g : Graph V E) (c : E → ℚ) (U : Finset (Finset V))
    (d : Finset V → ℚ) {T : Finset V} {J : Finset E} (hJ : Join g T J)
    (ht : ∀ S ∈ U, Disjoint T S) :
    score g (fun e => c e - Second.load g U d e) U d J = originalObjective g c U d J := by
  classical
  have he : cost (fun e => c e - Second.load g U d e) (ind J) =
      cost c (ind J) - ∑ S ∈ U, d S * mass (ind J) (g.cut S) := by
    rw [← Second.sum_load]
    simp only [cost,sub_mul,sum_sub_distrib]
  rw [score,he,originalObjective,sub_add,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro S hs
  have hp := hJ S
  rw [disjoint_iff_inter_eq_empty.mp (ht S hs),card_empty] at hp
  rw [mass_ind]
  by_cases hn : (J ∩ g.cut S).Nonempty
  · have hpos := card_pos.mpr hn
    have htwo : 2 ≤ ((J ∩ g.cut S).card : ℚ) := by
      exact_mod_cast (show 2 ≤ (J ∩ g.cut S).card by omega)
    rw [ite_eq_left hn,max_eq_left (sub_nonneg.mpr htwo)]
    ring
  · have hz : (J ∩ g.cut S).card = 0 := by
      exact Nat.eq_zero_of_not_pos (fun h => hn (card_pos.mp h))
    simp [hn,hz]

end Formula

variable (p : Input) (h : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "c" => RuntimeInputV9.typedCost p
local notation "π" => RuntimeInputV9.typedPrize p

/-- The selected join minimizes the original objective for arbitrary
first budgets, including those used in the strict transfer. -/
theorem runBudgeted_exact_objective {opt : Optimizer} (hc : OptimizerCorrect opt)
    (conn : Connected g) {x : E → ℚ} {y β : V → ℚ}
    (fxy : Feasible g r x y) (hβ : ∀ a, 0 ≤ β a) :
    ∃ (a : Assembly g r c π β) (route : ExecutableEulerV8.Route V E),
      RuntimeStrictBudget.RouteOutput p h (runBudgeted opt (p,List.ofFn β)) a.W a.output route ∧
      (∀ J, Join g a.T J →
        originalObjective g c a.grow.active a.grow.dur a.J ≤
          originalObjective g c a.grow.active a.grow.dur J) ∧
      value c π a.W a.output ≤ 3/2*cost c x + ∑ j,
        if j ∈ a.K then 4*(1-y j)*β j
        else (1-y j/4)*π j-2*y j*β j := by
  obtain ⟨a,route,hout,hbest,hb⟩ := runBudgeted_point p h hc conn fxy hβ
  refine ⟨a,route,hout,?_,hb⟩
  intro J hJ
  have ht (S : Finset V) (hs : S ∈ a.grow.active) : Disjoint a.T S :=
    (a.grow.outside S (mem_filter.mp hs).1 (mem_filter.mp hs).2).symm.mono_left a.tree.terminals
  simpa only [score_eq_original g c a.grow.active a.grow.dur a.join ht,
    score_eq_original g c a.grow.active a.grow.dur hJ ht] using hbest.2 J hJ

/-- Exact minimization of the original discounted objective in the actual
LP-free algorithm. The witness assembly includes the first tree, both
growth results, the minimum inclusion-minimal join, and the final tour. -/
theorem run_exact_objective {opt : Optimizer} (hc : OptimizerCorrect opt)
    (conn : Connected g) :
    ∃ (a : Assembly g r c π (fun v => 3*π v/8)) (route : ExecutableEulerV8.Route V E),
      RuntimeStrictBudget.RouteOutput p h (run opt p) a.W a.output route ∧
      (∀ J, Join g a.T J →
        originalObjective g c a.grow.active a.grow.dur a.J ≤
          originalObjective g c a.grow.active a.grow.dur J) ∧
      ∀ (x : E → ℝ) (y : V → ℝ), RealFeasible g r x y →
        (value c π a.W a.output : ℝ) ≤ 3/2*realLP c π y x := by
  obtain ⟨x,y,hxy,hopt⟩ := lp_real_min g r (RuntimeInputV9.typedCost_nonneg p h)
    (RuntimeInputV9.typedPrize_nonneg p h)
  have hp := RuntimeInputV9.typedPrize_nonneg p h
  have hβ : ∀ v, 0 ≤ (3*π v/8) := fun v => by have := hp v; positivity
  obtain ⟨a,route,hout,hbest,hb⟩ := runBudgeted_exact_objective p h hc conn hxy hβ
  have hout' : RuntimeStrictBudget.RouteOutput p h (run opt p) a.W a.output route := by
    rwa [run,RuntimeInputV9.budget1_eq p h]
  refine ⟨a,route,hout',hbest,?_⟩
  intro x' y' hxy'
  have hbase : value c π a.W a.output ≤ 3/2*lp c π y x := by
    refine hb.trans ?_
    rw [lp,mul_add,mul_sum]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro w _
    have hn := mul_nonneg (sub_nonneg.mpr (hxy.hy1 w)) (hp w)
    split <;> linarith only [hn]
  calc
    (value c π a.W a.output : ℝ) ≤ (3/2:ℝ)*(lp c π y x : ℝ) := by
      have hc : (value c π a.W a.output : ℝ) ≤ ((3/2:ℚ):ℝ)*(lp c π y x : ℝ) := by exact_mod_cast hbase
      convert hc using 1; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (hopt x' y' hxy') (by norm_num)

/-- The strict reference algorithm is also unconditional in correctness
once the abstract ordinary metric TSP algorithm is supplied. Its exact
discounted-join subroutine enumerates all masks; no polynomial runtime
is claimed. -/
theorem strict_reference_spec {η : ℚ} (hη : 0 < η) (hη' : η < 1)
    {metric : MetricInput → Output} (hm : RuntimeStrictBudget.MetricCorrect (2*η) metric)
    (conn : Connected g) :
    RuntimePipeline.Correct p h (strictRun Reference.optimize η metric p) (3/2-(2*η)^3/16) :=
  strictRun_spec p h Reference.optimize_correct hη hη' hm conn

/-- Exact LP-free baseline, conditional solely on the correctness and
bit-time certificate for the exact bounded epigraph solver. -/
theorem uniform_epigraph_three_halves {solver : RuntimeDiscountedOptimize.Solver}
    (hs : RuntimeDiscountedOptimize.SolverCorrect solver)
    (ht : ComputableInPolyTime solver RuntimeDirection.paramsEnc RuntimeDiscountedOptimize.answerEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime (run (RuntimeDiscountedOptimize.optimize K solver)) inputEnc outputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h (run (RuntimeDiscountedOptimize.optimize K solver) p) (3/2) := by
  obtain ⟨K,_⟩ := RuntimePipeline.uniform_time
  exact ⟨K,uniform_three_halves (RuntimeDiscountedOptimize.optimize_correct K hs)
    (RuntimeDiscountedOptimize.optimize_time K ht)⟩

/-- Exact manuscript strict algorithm at the ordinary metric TSP constant.
The remaining subroutines are precisely identified as the bounded
epigraph LP optimizer and ordinary metric TSP algorithm. -/
theorem uniform_epigraph_strict_at_kko {solver : RuntimeDiscountedOptimize.Solver}
    (hs : RuntimeDiscountedOptimize.SolverCorrect solver)
    (ht : ComputableInPolyTime solver RuntimeDirection.paramsEnc RuntimeDiscountedOptimize.answerEnc)
    {metric : MetricInput → Output} (hm : RuntimeStrictBudget.MetricCorrect kko metric)
    (hmt : ComputableInPolyTime metric metricEnc outputEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime (strictRun (RuntimeDiscountedOptimize.optimize K solver) (kko/2) metric)
        inputEnc outputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h
          (strictRun (RuntimeDiscountedOptimize.optimize K solver) (kko/2) metric p)
          (3/2-(1/10^108)/16) := by
  obtain ⟨K,_⟩ := RuntimePipeline.uniform_time
  have heq : 2*(kko/2) = kko := by ring
  have hη : 0 < kko/2 := div_pos kko_pos (by norm_num)
  have hη' : kko/2 < 1 := (div_lt_iff₀ (by norm_num : (0:ℚ)<2)).mpr (by linarith only [kko_range])
  have hm' : RuntimeStrictBudget.MetricCorrect (2*(kko/2)) metric := heq.symm ▸ hm
  obtain ⟨hK,hcorr⟩ := uniform_strict (RuntimeDiscountedOptimize.optimize_correct K hs)
    (RuntimeDiscountedOptimize.optimize_time K ht) hη hη' hm' hmt
  have hfac : (3/2-(2*(kko/2))^3/16 : ℚ) = 3/2-(1/10^108)/16 := by
    rw [heq,kko_cube]
  exact ⟨K,hK,fun p h conn => hfac ▸ hcorr p h conn⟩

#print axioms score_eq_original
#print axioms runBudgeted_exact_objective
#print axioms run_exact_objective
#print axioms strict_reference_spec
#print axioms uniform_epigraph_three_halves
#print axioms uniform_epigraph_strict_at_kko
end PCTSP.RuntimeLPFree
