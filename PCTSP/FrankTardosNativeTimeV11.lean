module

public import PCTSP.FrankTardosLoopV11

@[expose] public section

/-! Complete native Frank--Tardos compressor: clear denominators, run the
bounded LLL-based compression loop, cast back to rationals and split the
weight lists. Both FTCorrect and the multi-tape bit-time contract hold
of the very same compressor. -/
namespace PCTSP.FrankTardos
open RuntimeStrong WTAP.Frontier Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1500000

def rawFTInput (x : FTInput) : RawInput := (x.1,Active.clear (x.2.1++x.2.2))
def rawFTAll (x : FTInput) : List ℚ := (rawCompress (rawFTInput x)).map fun z : ℤ => (z:ℚ)
def rawFT (x : FTInput) : Weights := ((rawFTAll x).take x.2.1.length,(rawFTAll x).drop x.2.1.length)

theorem rawFTInput_time : ComputableInPolyTime rawFTInput ftInputEnc rawInputEnc := by
  let x := id' (encIn := ftInputEnc)
  exact x.fst'.prod (Active.clear_time.comp ((listAppend encRat).comp (x.snd'.fst'.prod x.snd'.snd')))

theorem rawFTAll_time : ComputableInPolyTime rawFTAll ftInputEnc (encList encRat) :=
  (ComputableInPolyTime.map rat_intCast).comp (rawCompress_time.comp rawFTInput_time)

theorem rawFT_time : ComputableInPolyTime rawFT ftInputEnc weightsEnc := by
  have n := (length_list encRat).comp (id' (encIn := ftInputEnc)).snd'.fst'
  exact (listTakeWithInput rawFTAll_time n).prod (listDropWithInput rawFTAll_time n)

theorem compressVec_cast {d k : ℕ} (h : k = d) (N : ℕ) (r : ZVec d) :
    List.ofFn (compressVec (@find) N (fun i : Fin k => r (Fin.cast h i))) =
      List.ofFn (compressVec (@find) N r) := by
  subst k
  rfl

theorem rawFTAll_eq (x : FTInput) :
    rawFTAll x = List.ofFn fun i : Fin (x.2.1++x.2.2).length => (compressVec (@find) x.1 (clearedVec (x.2.1++x.2.2)) i:ℚ) := by
  unfold rawFTAll rawFTInput
  rw [rawCompress_eq]
  let xs := x.2.1++x.2.2
  have he : (Active.clear xs).length = xs.length := by simp [Active.clear]
  have h : asVec (Active.clear xs) = fun i => clearedVec xs (Fin.cast he i) := by rfl
  change (List.ofFn (compressVec (@find) x.1 (asVec (Active.clear xs)))).map _ = _
  rw [h,compressVec_cast he,List.map_ofFn]
  rfl

theorem nativeCompress_concat (x : FTInput) :
    (nativeCompress x).1++(nativeCompress x).2 = rawFTAll x := by
  rw [rawFTAll_eq]
  let a := compressVec (@find) x.1 (clearedVec (x.2.1++x.2.2))
  let d := (x.2.1++x.2.2).length
  change (List.ofFn fun i : Fin x.2.1.length => (a (Fin.cast (List.length_append ..).symm (Fin.castAdd x.2.2.length i)):ℚ)) ++
      (List.ofFn fun i : Fin x.2.2.length => (a (Fin.cast (List.length_append ..).symm (Fin.natAdd x.2.1.length i)):ℚ)) =
      List.ofFn fun i : Fin d => (a i:ℚ)
  apply List.ext_getElem
  · simp [d]
  · intro n hn hm
    by_cases h : n < x.2.1.length
    · rw [List.getElem_append_left (by simpa using h),List.getElem_ofFn,List.getElem_ofFn]
      congr 2
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h),List.getElem_ofFn,List.getElem_ofFn]
      congr 2
      apply Fin.ext
      simp
      omega

theorem nativeCompress_eq_rawFT (x : FTInput) : nativeCompress x = rawFT x := by
  have hlen : (nativeCompress x).1.length = x.2.1.length := by simp [nativeCompress,compressed]
  unfold rawFT
  rw [← nativeCompress_concat,← hlen]
  apply Prod.ext <;> simp

/-- Full deterministic polynomial bit-time theorem for the exact
sign-preserving compressor in nativeCompress_correct. -/
theorem nativeCompress_time : ComputableInPolyTime nativeCompress ftInputEnc weightsEnc :=
  rawFT_time.of_enc_eq fun x => congrArg weightsEnc (nativeCompress_eq_rawFT x)

theorem nativeRawFT_correct : FTCorrect rawFT := by
  rw [show rawFT = nativeCompress from funext (fun x => (nativeCompress_eq_rawFT x).symm)]
  exact nativeCompress_correct

#print axioms nativeCompress_time
#print axioms nativeCompress_correct
end PCTSP.FrankTardos
