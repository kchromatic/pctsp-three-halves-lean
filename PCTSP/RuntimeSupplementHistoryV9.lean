module

public import PCTSP.RuntimeSupplementBridgeV9
public import PCTSP.RuntimeRescanV9
public import PCTSP.RuntimeScanHistoryV9

@[expose] public section

namespace PCTSP.RuntimeSupplement
open Finset WTAP.Frontier.Flow RuntimeGraphOps Growth Scan
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {V E : Type} [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable {r : V} {c x : E → ℚ} {β y : V → ℚ} {K T : Finset V} {B : Finset E}
variable {ls : List (RuntimeScan.TypedMerge V E)}

/-- The actual history log and the actual pruning certificate imply all
rescan certificates needed in the encoded supplement bound. -/
theorem history_rescan (d : Finished g {r} true c β)
    (h : RuntimeScan.MergeHistory g {r} ls d.f)
    (pr : Pruned g univ {r} d.f.D d.inactiveSet K B)
    (a : First.Trace g r c β K T B) (hfam : a.fam = d.f.fam)
    (R : Finset V) (hrk : R ⊆ K) (hr : r ∈ R) :
    ∃ f : First.Rescan g a.fam K R B,
      maskAnd (mask k B) (RuntimeScan.scan ((netPack g v k,ls.map (RuntimeScan.packMerge v k)),mask v R)).2.1 = mask k f.F := by
  have hq : ({r} : Finset V) ⊆ R := singleton_subset_iff.mpr hr
  have hh : ¬ Disjoint (univ : Finset V) R := fun hd => disjoint_left.mp hd (mem_univ r) hr
  have all : d.f.survivors R = univ := by
    simp [Forest.survivors,d.spanning rfl,Forest.live,hh]
  obtain ⟨F,hF,head,he,hscan⟩ := RuntimeScan.scan_history v k h R hq
  rw [all,← hfam] at hscan
  exact RuntimeScan.rescan_valid g v k (ls.map (RuntimeScan.packMerge v k)) pr hrk hr
    ⟨F,head,he,hF,hscan⟩

/-- No separately supplied rescan certificate is needed if the merger log
has been refined to a genuine chronological history of the first growth. -/
theorem valid_history (d : Finished g {r} true c β)
    (h : RuntimeScan.MergeHistory g {r} ls d.f)
    (pr : Pruned g univ {r} d.f.D d.inactiveSet K B)
    (a : First.Trace g r c β K T B) (hfam : a.fam = d.f.fam)
    (hx : ∀ e, 0 ≤ x e) (hy0 : ∀ w, 0 ≤ y w) (hy1 : ∀ w, y w ≤ 1) (hyr : y r = 1)
    (hcut : ∀ S : Finset V, r ∉ S → ∀ w ∈ S, 2 * y w ≤ mass x (g.cut S)) :
    let u := fun e => (supplement (pack g v k (ls.map (RuntimeScan.packMerge v k)) K T B y)).getD (k e).val 0
    (∀ e, 0 ≤ u e) ∧ (∀ e ∉ B, u e = 0) ∧
      (∀ S : Finset V, r ∉ S → oddCut T S → 1 ≤ mass (fun e => x e / 2 + u e) (g.cut S)) ∧
      (∑ e ∈ B, c e) + cost c u ≤ cost c x +
        ∑ w, if w ∈ K then 4 * (1 - y w) * β w else -(2 * y w * β w) := by
  apply valid g v k (ls.map (RuntimeScan.packMerge v k)) K T B y a hx hy0 hy1 hyr hcut
  intro t ht
  have hr : r ∈ First.marks K y t := mem_filter.mpr ⟨a.root,by rw [hyr]; exact (ExecutableSupplementV7.thresholds_spec y hy0 hy1).1 t ht⟩
  exact history_rescan g v k d h pr a hfam _ (filter_subset _ _) hr

#print axioms valid_history
end PCTSP.RuntimeSupplement
