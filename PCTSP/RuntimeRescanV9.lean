module

public import PCTSP.RuntimeRootPruneBridgeV9
public import PCTSP.RuntimeScanBridgeV9

@[expose] public section

namespace PCTSP.RuntimeScan
set_option linter.unusedSectionVars false
open Finset Scan WTAP.Frontier.Flow RuntimeGraphOps
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable {W K R : Finset V} {D B F : Finset E} {r : V} {fam : Finset (Finset V)}

/-- The scan restricted to surviving edges computes the exact rescan mask.
The simultaneous pruning restriction certificate is sufficient for
connectivity; it is not necessary to recompute pruning for each threshold. -/
theorem rescan_valid (ls : List Merge) {frozen : Finset V → Prop}
    (pr : Pruned g W {r} D frozen K B) (hrk : R ⊆ K) (hr : r ∈ R)
    (hscan : ∃ F head, (scan ((netPack g v k,ls),mask v R)).2.1 = mask k F ∧
      F ⊆ D ∧ Result g fam W R F head) :
    ∃ f : First.Rescan g fam K R B,
      maskAnd (mask k B) (scan ((netPack g v k,ls),mask v R)).2.1 = mask k f.F := by
  obtain ⟨F,head,he,hsub,hres⟩ := hscan
  have hq : ({r} : Finset V) ⊆ R := singleton_subset_iff.mpr hr
  let I := F ∩ B
  have root : Rooted g K R I := by
    obtain ⟨L,hl,hb,root⟩ := pr.restr R hrk hq F hsub hres.rooted
    have hlI : L ⊆ I := fun _ h => mem_inter.mpr ⟨hl h,hb h⟩
    refine ⟨fun e hh => pr.rooted.supp e (mem_inter.mp hh).2,?_⟩
    intro S hd w hw hwS
    obtain ⟨e,he,hc⟩ := root.cut S hd w hw hwS
    exact ⟨e,hlI he,hc⟩
  have guard : Guard g fam R I head := hres.guard.sub inter_subset_left
  let f : First.Rescan g fam K R B := ⟨I,head,inter_subset_right,guard.ends,root.reach,guard.one,
    fun S hs hd => guard.zero S hs (fun j => hd j.symm)⟩
  refine ⟨f,?_⟩
  rw [he,maskAnd_mask]
  change mask k (B ∩ F) = mask k (F ∩ B)
  rw [inter_comm]

#print axioms rescan_valid
end PCTSP.RuntimeScan
