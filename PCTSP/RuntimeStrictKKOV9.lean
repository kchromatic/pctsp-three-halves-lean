module

public import PCTSP.RuntimeStrictCompleteV9

@[expose] public section

namespace PCTSP.RuntimeStrictBudget
open Turing.MultiTapeTM Model Transfer
set_option maxHeartbeats 1500000

/-- Instantiation at the ordinary metric constant used in the paper.
The machine and correctness of the graph-lifted metric subroutine
remain explicit assumptions. -/
theorem uniform_strict_at_kko {metric : MetricInput → Output}
    (hm : MetricCorrect kko metric)
    (ht : ComputableInPolyTime metric metricEnc outputEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime (runWithMetric K (kko/2) metric) inputEnc outputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h (runWithMetric K (kko/2) metric p)
          (3/2-(1/10^108)/16) := by
  have heq : 2*(kko/2) = kko := by ring
  have hη : 0 < kko/2 := div_pos kko_pos (by norm_num)
  have hη' : kko/2 < 1 := (div_lt_iff₀ (by norm_num : (0:ℚ)<2)).mpr (by linarith only [kko_range])
  have hm' : MetricCorrect (2*(kko/2)) metric := heq.symm ▸ hm
  obtain ⟨K,hK,hcorr⟩ := uniform_strict hη hη' hm' ht
  have hfac : (3/2-(2*(kko/2))^3/16 : ℚ) = 3/2-(1/10^108)/16 := by
    rw [heq,kko_cube]
  exact ⟨K,hK,fun p h conn => hfac ▸ hcorr p h conn⟩

#print axioms uniform_strict_at_kko
end PCTSP.RuntimeStrictBudget
