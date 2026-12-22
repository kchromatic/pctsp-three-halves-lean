module

public import PCTSP.RoutingScanV13
public import PCTSP.RuntimeLPFreeTightnessV10

@[expose] public section

/-! Discharge the exact tape-level multipath contract of the earlier
release. This includes all positive rational losses, and all ratios which
can actually occur for a certified graph solver. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

variable {ρ η : ℚ}

def solve (G : GraphAlgo) (η : ℚ) : Suite := iterateRun G η (steps η)

theorem solve_time (hg : TimedGraph G) (η : ℚ) : Fast (solve G η) :=
  iterate_time hg η _

theorem solve_correct (hc : Certified G ρ) (hr : 1 ≤ ρ) (hu : ρ ≤ 3/2)
    (he : 0 < η) (hm : η ≤ 1) (k : ℕ) :
    MultiCorrect (ρ+η) k (solve G η k) := by
  intro N d π ps hd hn hl
  obtain ⟨R,hR,hrc⟩ := vertex_root d hd hc (by linarith)
  let F := multipath (List.finRange N) d η R
  let a := F k π ps
  have hb : Good d (ρ+η) F := multipath_bound (by simp) hd hrc hr hu he hm
  refine ⟨a.blocks,a.sites,a.used,?_,a.tracks,fun _ _ hp => hb k π hn hp hl⟩
  rw [pack_eq]
  exact iterate_pack hd hR η (steps η) k π hn ps hl

theorem correct_mono {f : MultiSolver} (hf : MultiCorrect ρ k f) (h : ρ ≤ η) :
    MultiCorrect η k f := by
  intro N d π ps hd hn hl
  obtain ⟨xs,W,n,ho,hx,hb⟩ := hf N d π ps hd hn hl
  refine ⟨xs,W,n,ho,hx,fun U m hp => (hb U m hp).trans ?_⟩
  exact mul_le_mul_of_nonneg_right h (add_nonneg (travel_nn hd m) (fee_nn hn U))

open RuntimeLPFree.TightExample in
theorem certified_ge_one (hc : Certified G ρ) : 1 ≤ ρ := by
  obtain ⟨W,n,_,_,hp,_,hb⟩ := hc input valid connected
  obtain ⟨⟨U,m,hm,hv⟩,hl⟩ := optimum_value
  have h := (hl W n hp).trans (hb U m hm)
  rw [hv] at h
  linarith

theorem multi_transfer (k : ℕ) : LiMultiTransfer k := by
  intro α κ hκ A ht hc
  have ha := certified_ge_one (ρ := α) (G := A) hc
  let η := min κ 1
  have he : 0 < η := lt_min hκ (by norm_num)
  have he' : η ≤ 1 := min_le_right _ _
  have hk : η ≤ κ := min_le_left _ _
  by_cases hu : α ≤ 3/2
  · exact ⟨solve A η k,correct_mono (solve_correct (G := A) hc ha hu he he' k) (by linarith),
      solve_time ht η k⟩
  obtain ⟨K,hK,hg⟩ := RuntimeProjected.three_halves
  let A' := RuntimeLPFree.run (RuntimeProjected.optimize (RuntimeProjected.native K))
  have hg' : Certified A' (3/2) := hg
  exact ⟨solve A' η k,correct_mono (solve_correct hg' (by norm_num) le_rfl he he' k)
    (by linarith),solve_time hK η k⟩

theorem strict_multi {ε : ℚ} (he : 0 < ε) (hu : ε ≤ 1/2)
    {r : RuntimeSubtour.Rounder} (hr : RuntimeSubtour.GivenOptimalCorrect ε r)
    (ht : ComputableInPolyTime r RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc)
    (k : ℕ) :
    ∃ B : MultiSolver, MultiCorrect (3/2-ε^3/24) k B ∧ Timed B := by
  obtain ⟨K,hK,hG⟩ := RuntimeProjected.strict_transfer he hu hr ht
  rw [← TwoBudgets.routing_loss]
  exact multi_transfer k _ _ (by positivity) (RuntimeProjected.strict K ε r) hK hG

theorem strict_ordered_time {ε : ℚ} (he : 0 < ε) (hu : ε ≤ 1/2)
    {r : RuntimeSubtour.Rounder} (hr : RuntimeSubtour.GivenOptimalCorrect ε r)
    (ht : ComputableInPolyTime r RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc)
    (k : ℕ) :
    ∃ B : MultiSolver, ComputableInPolyTime (orderedRun B) orderedEnc citiesEnc ∧
      ∀ (N : ℕ) (d : Fin N → Fin N → ℚ) (π : Fin N → ℚ) (s : Fin N) (req : List (Fin N)),
        Split.Metric d → (∀ v, 0 ≤ π v) → (s::req).Nodup → (s::req).length ≤ k →
        ∃ (ys : List (Fin N)) (W : Finset (Fin N)) (n : Fin N × Fin N → ℕ),
          orderedRun B (packOrder d π (s::req)) = (s::ys).map Fin.val ∧
          Trace (pairs (Fin N)) s s (s::ys) n ∧ req.Sublist ys ∧
          (s::ys).Nodup ∧ (s::ys).toFinset = W ∧
          ∀ U m, Simple s req U m → value (pairCost d) π W n ≤ (3/2-ε^3/24) * value (pairCost d) π U m := by
  obtain ⟨B,hb,ht'⟩ := strict_multi he hu hr ht k
  exact ⟨B,orderedRun_time ht',fun _ d π s req => orderedRun_spec hb d π s req⟩

end PCTSP.RoutingReduction.Tape
