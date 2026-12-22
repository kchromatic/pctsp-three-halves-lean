module

public import PCTSP.PartialParityV13
public import PCTSP.RuntimeSupplementHistoryV9

@[expose] public section

/-! A direct algorithm for prescribed U. The input contains the actual merge
history and pruned tree, vertex and edge masks, and no fractional LP point. -/
namespace PCTSP.PartialParity
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset RuntimeGraphOps Growth Scan
set_option maxHeartbeats 900000

abbrev Input := RuntimeScan.Params × ((Mask × Mask) × (Mask × Mask))
abbrev inputEnc := encProd RuntimeScan.paramsEnc (encProd maskPairEnc maskPairEnc)

def correctParity (p : Input) : Mask :=
  let R := maskDiff p.2.1.1 p.2.1.2
  let F := maskAnd p.2.2.1 (RuntimeScan.scan (p.1,R)).2.1
  RuntimeCopies.copies (((p.1.1,F),R),p.2.2.2)

theorem correctParity_time : ComputableInPolyTime correctParity inputEnc maskEnc := by
  let p := id' (encIn := inputEnc)
  have R := maskDiff_time.comp p.snd'.fst'
  have S := RuntimeScan.scan_time.comp (p.fst'.prod R)
  have F := maskAnd_time.comp (p.snd'.snd'.fst'.prod S.snd'.fst')
  exact RuntimeCopies.copies_time.comp (((p.fst'.fst'.prod F).prod R).prod p.snd'.snd'.snd')

variable {V E : Type} [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable {r : V} {c : E → ℚ} {β : V → ℚ} {K T : Finset V} {B : Finset E}
variable {ls : List (RuntimeScan.TypedMerge V E)}

theorem correctParity_spec (d : Finished g {r} true c β)
    (h : RuntimeScan.MergeHistory g {r} ls d.f)
    (pr : Pruned g univ {r} d.f.D d.inactiveSet K B)
    (a : First.Trace g r c β K T B) (hfam : a.fam = d.f.fam)
    (U : Finset V) (hU : U ⊆ K \ {r}) :
    ∃ I, correctParity ((netPack g v k,ls.map (RuntimeScan.packMerge v k)),
      ((mask v K,mask v U),(mask k B,mask v T))) = mask k I ∧ Result a U I := by
  have hr : r ∉ U := fun h => (mem_sdiff.mp (hU h)).2 (mem_singleton_self _)
  let R := First.marks K (heights U) 1
  have hr' : r ∈ R := by
    rw [show R = K \ U from marks_eq K U]
    exact mem_sdiff.mpr ⟨a.root,hr⟩
  obtain ⟨f,hf⟩ := RuntimeSupplement.history_rescan g v k d h pr a hfam R (filter_subset _ _) hr'
  obtain ⟨I,hI,hi,hp⟩ := RuntimeCopies.copies_valid g v k f.F R T
    (fun w hw => f.reach w (a.terminals hw))
  let p : First.Copies a R := ⟨I,f.head,Subset.trans hI f.sub,
    fun e he => f.ends e (hI he),fun C hC => le_trans (First.enter_mono hI) (f.one C hC),
    fun C hC h => Nat.eq_zero_of_le_zero (le_trans (First.enter_mono hI) (f.zero C hC h).le),hp⟩
  refine ⟨I,?_,of_copies a hr p⟩
  simp only [correctParity,maskDiff_mask,← marks_eq K U]
  rw [hf]
  exact hi

end PCTSP.PartialParity
