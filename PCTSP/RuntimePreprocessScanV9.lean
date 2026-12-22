module

public import PCTSP.RuntimePreprocessInputSpecV9

@[expose] public section

namespace PCTSP.RuntimePreprocess
open Finset Model Model.PointwiseV7 WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps Growth Scan
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (e : E ≃ Fin M)
variable {r : V} {c : E → ℚ} {π : V → ℚ} {K : Finset V} {B : Finset E}

theorem second_scan (q : RuntimeGrowthTape.Prefix g K false c (fun a => π a/4))
    (d : Finished g K false c (fun a => π a/4)) (hm : RuntimeGrowthTape.FinishedMatch q d)
    (J : Finset E) :
    ∃ (D : Finset E) (head : E → V),
      (RuntimeFinal.scan (RuntimeFinal.pack g v e r K B J
        (q.ls.map (RuntimeScan.packMerge v e)) (frozenList q.u.run q.rs)
        (partsList q.u.run q.rs))).2.1 = mask e D ∧
        D ⊆ d.f.D ∧
        Scan.Result g d.f.fam (d.f.survivors (marks g K J)) (marks g K J) D head := by
  have hist : RuntimeScan.MergeHistory g K q.ls d.f := by
    rw [hm.2.2.2]
    exact q.history
  have sub : K ⊆ marks g K J := by
    intro a ha
    simp [Model.marks,ha]
  obtain ⟨D,hD,head,hs,hres⟩ := RuntimeScan.scan_history v e hist (marks g K J) sub
  refine ⟨D,head,?_,hD,hres⟩
  unfold RuntimeFinal.scan
  rw [RuntimeFinal.marked_pack]
  exact hs

#print axioms second_scan
end PCTSP.RuntimePreprocess
