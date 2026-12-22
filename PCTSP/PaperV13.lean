module

public import PCTSP.RoutingPhiTimeV13

@[expose] public section

/-!
# Prize-Collecting TSP at and below Three Halves

The baseline is unconditional. The strict theorem takes a timed metric-TSP
rounder on an optimal subtour solution as its sole external mathematical input.
The LP solver, the PCTSP transfers, and the fixed-terminal routing reductions
are internal. All constants are rational. Each time bound concerns the same
encoded algorithm for which the approximation guarantee is proved.
-/
namespace PCTSP.PaperV13
open Model Ordered RuntimeOrdered Transfer RoutingReduction RoutingReduction.Tape
open Turing.MultiTapeTM
set_option maxHeartbeats 2400000

/-- All feasible real points of the degree-free vertex cut LP are compared
against a single closed walk. See RuntimePipeline.Correct for the output relation. -/
def Vertex (α : ℚ) : Prop :=
  ∃ A : GraphAlgo, TimedGraph A ∧ Certified A α

/-- Edge and vertex penalties are compared against the mixed cut LP. -/
def Mixed (β : ℚ) : Prop :=
  ∃ A : RuntimeMixed.Input → RuntimeMixed.Output,
    ComputableInPolyTime A RuntimeMixed.inputEnc RuntimeMixed.outputEnc ∧
    ∀ p (h : RuntimeMixed.InputValid p), Connected (RuntimeInputV9.typedGraph p.1 h.base) →
      RuntimeMixed.Correct p h (A p) β

/-- The size bound k is fixed before the choice of machine, while the
metric, penalties, and distinguished vertices belong to the input. -/
def OrderedTours (β : ℚ) (k : ℕ) : Prop :=
  ∃ B : MultiSolver, ComputableInPolyTime (orderedRun B) orderedEnc citiesEnc ∧
    ∀ (N : ℕ) (d : Fin N → Fin N → ℚ) (π : Fin N → ℚ) (s : Fin N) (req : List (Fin N)),
      Split.Metric d → (∀ v, 0 ≤ π v) → (s::req).Nodup → (s::req).length ≤ k →
      ∃ (ys : List (Fin N)) (W : Finset (Fin N)) (n : Fin N × Fin N → ℕ),
        orderedRun B (packOrder d π (s::req)) = (s::ys).map Fin.val ∧
        Trace (pairs (Fin N)) s s (s::ys) n ∧ req.Sublist ys ∧
        (s::ys).Nodup ∧ (s::ys).toFinset = W ∧
        ∀ U m, Simple s req U m → value (pairCost d) π W n ≤ β * value (pairCost d) π U m

/-- The three fixed-terminal results compare to integral feasible solutions. -/
def FixedTerminals (β : ℚ) : Prop :=
  ∀ k : ℕ, (∃ f : MultiSolver, MultiCorrect β k f ∧ Timed f) ∧
    OrderedTours β k ∧ (∃ g : PhiMachine, PhiCorrect β k g ∧ PhiTimed g)

theorem three_halves : Vertex (3/2) := by
  obtain ⟨K,ht,hc⟩ := RuntimeProjected.three_halves
  exact ⟨RuntimeLPFree.run (RuntimeProjected.optimize (RuntimeProjected.native K)),ht,hc⟩

theorem transfer {ε : ℚ} (he : 0 < ε) (hu : ε ≤ 1/2)
    {r : RuntimeSubtour.Rounder} (hr : RuntimeSubtour.GivenOptimalCorrect ε r)
    (ht : ComputableInPolyTime r RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc) :
    Vertex (3/2-ε^3/16) ∧ Mixed (3/2-ε^3/24) ∧ FixedTerminals (3/2-ε^3/24) := by
  obtain ⟨K,hK,hA⟩ := RuntimeProjected.strict_transfer he hu hr ht
  let m := ⌈72/ε^3⌉₊
  obtain ⟨L,hL,hB⟩ := RuntimeProjected.mixed_transfer he hu hr ht m (Nat.le_ceil _)
  refine ⟨⟨RuntimeProjected.strict K ε r,hK,hA⟩,
    ⟨RuntimeMixed.runWith m (RuntimeProjected.strict L ε r),hL,hB⟩,?_⟩
  intro k
  exact ⟨strict_multi he hu hr ht k,strict_ordered_time he hu hr ht k,strict_phi_time he hu hr ht k⟩

/-- KKO at the conservative parameter 10^(-36). The two hypotheses
refer to correctness and polynomial running time of one ordinary TSP
rounder. Neither its existence nor KKO's proof is asserted here. -/
theorem at_kko {r : RuntimeSubtour.Rounder}
    (hr : RuntimeSubtour.GivenOptimalCorrect kko r)
    (ht : ComputableInPolyTime r RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc) :
    Vertex (3/2-(1/10^108)/16) ∧ Mixed (3/2-(1/10^108)/24) ∧
      FixedTerminals (3/2-(1/10^108)/24) := by
  have h := transfer kko_pos kko_range hr ht
  rw [kko_cube] at h
  exact h

theorem strict_constants :
    (3/2-(1/10^108)/16 : ℚ) < 3/2 ∧ (3/2-(1/10^108)/24 : ℚ) < 3/2 :=
  ⟨sub_lt_self _ (by positivity),kko_strict⟩

end PCTSP.PaperV13
