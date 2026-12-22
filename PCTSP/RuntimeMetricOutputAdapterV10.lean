module

public import PCTSP.RuntimeMetricOutputOracleV10
public import PCTSP.RuntimeMetricInputCompressV10

@[expose] public section

/-! Computational adapter from an ordinary positive metric TSP solver to
PCTSP's actual graph-level strict rounding tape. The fractional vector
is needed only by the performance comparison, not by the metric solver. -/
namespace PCTSP.RuntimeMetricOutput
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model
set_option maxHeartbeats 1500000

/-- The actual graph-level subroutine: compute the positive representatives,
handle at most two cities, expand every metric step to shortest paths,
and attach the missing high vertices in zero-cost excursions. -/
def metricBranch (solve : OrdinarySolver) (q : RuntimeStrictBudget.MetricInput) : RuntimePipeline.Output :=
  let p := q.2.1
  let H := q.2.2.1
  lift RuntimeMetricInput.shortest p (RuntimeMetricInput.assignments p H)
    (chooseCities solve (RuntimeMetricInput.metricTape p H))

theorem metricBranch_time {solve : OrdinarySolver}
    (hs : ComputableInPolyTime solve metricTapeEnc cityEnc) :
    ComputableInPolyTime (metricBranch solve) RuntimeStrictBudget.metricEnc RuntimePipeline.outputEnc := by
  let q := id' (encIn := RuntimeStrictBudget.metricEnc)
  have t := q.snd'.fst'.prod q.snd'.snd'.fst'
  have a := (RuntimeMetricInput.assignments_time.comp t)
  have s := (chooseCities_time hs).comp (RuntimeMetricInput.metricTape_time.comp t)
  exact (lift_time RuntimeMetricInput.shortest_time).comp ((q.snd'.fst'.prod a).prod s)

#print axioms metricBranch_time
end PCTSP.RuntimeMetricOutput
