module

public import PCTSP.RoutingRootV13
public import PCTSP.RoutingPhiV13

@[expose] public section

/-! Composition for all three variants in the fixed-terminal corollary. -/
namespace PCTSP.RoutingReduction
open Model Ordered RuntimeSubtour Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1500000

theorem strict_phi {ε : ℚ} (he : 0 < ε) (hu : ε ≤ 1/2)
    {r : RuntimeSubtour.Rounder} (hr : RuntimeSubtour.GivenOptimalCorrect ε r)
    (ht : ComputableInPolyTime r RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc)
    {N k : ℕ} {d : Fin N → Fin N → ℚ} (hd : Split.Metric d)
    {π : Fin N → ℚ} (hn : ∀ x, 0 ≤ π x)
    {I T : Finset (Fin N)} {P : Finset (Finset (Fin N))} {s : Fin N}
    (hk : I.card ≤ k) (hs : s ∈ I) (hT : T ⊆ I) (heven : Even T.card)
    (hP : ∀ D ∈ P, D ⊆ I) :
    ∃ G : GraphAlgo, Certified G (3/2-ε^3/16) ∧
      ∃ R : Root (Fin N), Realizes G (packMatrix d) R ∧
        let F := multipath (List.finRange N) d (ε^3/48) R
        let a := solvePhi (List.finRange N) d F k π I T P s
        Good d (3/2-ε^3/24) F ∧ Phi I T P a.1 a.2 ∧
        ∀ W n, Phi I T P W n →
          objective d π a ≤ (3/2-ε^3/24) * value (pairCost d) π W n := by
  obtain ⟨G,_,hc,h⟩ := strict_routing he hu hr ht
  obtain ⟨R,hR,hF⟩ := h N d hd
  exact ⟨G,hc,R,hR,hF,phi_bound (by simp) hF hn hk hs hT heven hP⟩

end PCTSP.RoutingReduction
