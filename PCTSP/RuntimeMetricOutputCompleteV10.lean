module

public import PCTSP.RuntimeMetricOutputAdapterV10
public import PCTSP.RuntimeStrictKKOV9

@[expose] public section

namespace PCTSP.RuntimeMetricOutput
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model
set_option maxHeartbeats 1500000

variable (p : Input) (hp : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p hp
local notation "r" => RuntimeInputV9.typedRoot p hp
local notation "c" => RuntimeInputV9.typedCost p
local notation "v" => Equiv.refl V

/-- The actual native shortest-path algorithm supplies its exact metric
witness table on every valid connected graph. -/
theorem native_pathTable (conn : Connected g) :
    ∃ (d : V → V → ℚ) (P : V → V → ExecutableEulerV8.Route V E),
      Split.Metric d ∧ (∀ e, d ((g).a e) ((g).b e) ≤ c e) ∧
      PathTable p hp RuntimeMetricInput.shortest d P ∧
      ∀ a b : V, RuntimeMetricInput.distance (p,(a.val,b.val)) = d a b := by
  obtain ⟨d,hd,he,hpaths⟩ := RuntimeMetricInput.shortest_refines p hp conn
  obtain ⟨P,hP⟩ := pathTable_of_pointwise p hp RuntimeMetricInput.shortest d (by
    intro a b
    obtain ⟨q,hq,hv,hfin,hcost⟩ := hpaths a b
    exact ⟨q,hq,⟨hv,hfin,hcost⟩⟩)
  exact ⟨d,P,hd,he,hP,fun a b => by rw [RuntimeMetricInput.distance,hP.packed];rfl⟩

/-- Actual graph metric-branch guarantee after the compression refinement.
No executable fractional-splitting premise: `cities_bound` uses the
existential comparison point supplied by parsimony. -/
theorem metricBranch_refines {ε : ℚ} {solve : OrdinarySolver}
    (hs : OrdinaryCorrect ε solve) (hε : ε ≤ 1/2)
    (H : Finset V) (z : E → ℚ)
    (d : V → V → ℚ) (P : V → V → ExecutableEulerV8.Route V E)
    (hpath : PathTable p hp RuntimeMetricInput.shortest d P)
    (as : List V) (zs : List (V × V))
    (ha : RuntimeMetricInput.assignments p (mask v H) = packAssignment p zs)
    (ht : RuntimeMetricInput.metricTape p (mask v H) = packMetric as d)
    (hn : as.Nodup) (hr : as.head? = some r)
    (hsub : as.toFinset ⊆ H) (hm : Split.Metric d)
    (hpos : ∀ a ∈ as, ∀ b ∈ as, a ≠ b → 0 < d a b)
    (hzero : ∀ ab ∈ zs, d ab.1 ab.2 = 0 ∧ d ab.2 ab.1 = 0)
    (hcov : ∀ b ∈ H, ∃ a ∈ as, (a,b) ∈ zs)
    (hd : ∀ e, d ((g).a e) ((g).b e) ≤ c e)
    (hz : ∀ e, 0 ≤ z e) (hw : Transfer.TerminalCuts g H z) :
    ∃ W n route,
      RuntimeStrictBudget.RouteOutput p hp (metricBranch solve (true,(p,(mask v H,List.ofFn z)))) W n route ∧
      H ⊆ W ∧ cost c (Model.counts n) ≤ (3/2-ε)*cost c z := by
  obtain ⟨bs,hb,hclosed,hc,hle⟩ := cities_bound hs hε p hp as H d z hn hr hsub hm hpos hd hz hw
  have hcov' : ∀ b ∈ H, ∃ a ∈ r::bs, (a,b) ∈ zs := by
    intro b hb
    obtain ⟨a,ha,hab⟩ := hcov b hb
    exact ⟨a,hc a ha,hab⟩
  obtain ⟨W,n,route,hroute,hcover,hcost⟩ := lift_spec hpath zs bs H hzero hclosed hcov'
  have he : metricBranch solve (true,(p,(mask v H,List.ofFn z))) =
      lift RuntimeMetricInput.shortest p (packAssignment p zs) (packCities p bs) := by
    unfold metricBranch
    dsimp only
    rw [ha,ht,hb]
    rfl
  exact ⟨W,n,route,he ▸ hroute,hcover,hcost.trans_le hle⟩

/-- The graph-level strict rounding contract now follows from the ordinary
positive metric TSP solver contract alone. All graph-to-metric and
metric-to-graph computation is concrete and separately time-certified. -/
theorem metricBranch_correct {ε : ℚ} {solve : OrdinarySolver}
    (hs : OrdinaryCorrect ε solve) (hε : ε ≤ 1/2) :
    RuntimeStrictBudget.MetricCorrect ε (metricBranch solve) := by
  intro p hp H z conn hr hz hw
  obtain ⟨d,P,hm,hedge,hpath,hd⟩ := native_pathTable p hp conn
  obtain ⟨vs,zs,hn,hroot,hsub,hpos,hzero,hcov,ht,ha⟩ :=
    RuntimeMetricInput.compress_refines p hp d hd hm H hr
  exact metricBranch_refines p hp hs hε H z d P hpath vs zs ha ht hn hroot
    (fun a h => hsub a (List.mem_toFinset.mp h)) hm hpos hzero hcov hedge hz hw

open RuntimeStrictBudget in
/-- The strict machine theorem with just the ordinary positive-metric
solver and its runtime as external assumptions. -/
theorem uniform_strict_from_ordinary {ε : ℚ}
    (hε : 0 < ε) (hε' : ε ≤ 1/2) {solve : OrdinarySolver}
    (hs : OrdinaryCorrect ε solve)
    (ht : ComputableInPolyTime solve metricTapeEnc cityEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime (runWithMetric K (ε/2) (metricBranch solve))
        RuntimeInputV9.inputEnc RuntimePipeline.outputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h (runWithMetric K (ε/2) (metricBranch solve) p) (3/2-ε^3/16) := by
  have he : 2*(ε/2) = ε := by ring
  have hm : MetricCorrect (2*(ε/2)) (metricBranch solve) :=
    he.symm ▸ metricBranch_correct hs hε'
  obtain ⟨K,hK,hc⟩ := uniform_strict (η := ε/2) (by linarith) (by linarith) hm (metricBranch_time ht)
  exact ⟨K,hK,fun p h conn => by simpa [he] using hc p h conn⟩

open RuntimeStrictBudget Transfer in
/-- Exact advertised numerical factor, conditional solely on the ordinary
metric-TSP strengthened rounding machine, without graph-lift assumptions. -/
theorem uniform_strict_at_kko_from_ordinary {solve : OrdinarySolver}
    (hs : OrdinaryCorrect kko solve)
    (ht : ComputableInPolyTime solve metricTapeEnc cityEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime (runWithMetric K (kko/2) (metricBranch solve))
        RuntimeInputV9.inputEnc RuntimePipeline.outputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h (runWithMetric K (kko/2) (metricBranch solve) p)
          (3/2-(1/10^108)/16) :=
  uniform_strict_at_kko (metricBranch_correct hs kko_range) (metricBranch_time ht)

#print axioms native_pathTable
#print axioms metricBranch_refines
#print axioms metricBranch_correct
#print axioms uniform_strict_from_ordinary
#print axioms uniform_strict_at_kko_from_ordinary
end PCTSP.RuntimeMetricOutput
