module

public import PCTSP.RuntimeCopiesV9
public import PCTSP.RuntimeSupplementV9Defs

@[expose] public section

namespace PCTSP.RuntimeSupplement
open WTAP.Frontier.Flow WTAP.Frontier.ParityCut Turing.MultiTapeTM ComputableInPolyTime RuntimeGraphOps
set_option maxHeartbeats 1500000
theorem marks_time : ComputableInPolyTime (fun z : Input × ℚ => marks z.1 z.2)
    (encProd inputEnc encRat) maskEnc := by
  let q := fst (encProd inputEnc encRat) encUnary
  let i := snd (encProd inputEnc encRat) encUnary
  have K := listGetDWithInput q.fst'.snd'.fst'.fst' i false
  have y := listGetDWithInput q.fst'.snd'.snd' i 0
  exact listTabulate ((length_list encBool).comp (fst inputEnc encRat).snd'.fst'.fst') (bool_and.comp (K.prod (rat_le' q.snd' y)))

theorem pick_time : ComputableInPolyTime (fun z : Input × ℚ => pick z.1 z.2)
    (encProd inputEnc encRat) maskEnc := by
  let p := fst inputEnc encRat
  have R := marks_time
  have S := RuntimeScan.scan_time.comp (p.fst'.prod R)
  have F := maskAnd_time.comp (p.snd'.fst'.snd'.fst'.prod S.snd'.fst')
  exact RuntimeCopies.copies_time.comp (((p.fst'.fst'.prod F).prod R).prod p.snd'.fst'.snd'.snd')

theorem piece_time : ComputableInPolyTime (fun z : (Input × ℕ) × (ℚ × ℚ) => piece z.1.1 z.1.2 z.2)
    (encProd (encProd inputEnc encUnary) (encProd encRat encRat)) encRat := by
  let p := fst (encProd inputEnc encUnary) (encProd encRat encRat)
  let tw := snd (encProd inputEnc encUnary) (encProd encRat encRat)
  have I := pick_time.comp (p.fst'.prod tw.fst')
  exact (listGetDWithInput I p.snd' false).ite tw.snd' (const 0)

theorem value_time : ComputableInPolyTime (fun z : Input × ℕ => value z.1 z.2)
    (encProd inputEnc encUnary) encRat := by
  let p := fst inputEnc encUnary
  have ts := RuntimeInputV9.thresholdPairs_time.comp p.snd'.snd'
  exact rat_sum.comp (mapWithInput ts piece_time)

theorem supplement_time : ComputableInPolyTime supplement inputEnc ratListEnc :=
  listTabulate ((length_list edgeEnc).comp (fst RuntimeScan.paramsEnc (encProd (encProd maskEnc (encProd maskEnc maskEnc)) ratListEnc)).fst'.snd') value_time

#print axioms supplement_time
end PCTSP.RuntimeSupplement
