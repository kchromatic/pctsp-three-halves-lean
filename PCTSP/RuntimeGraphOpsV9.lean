module

public import PCTSP.RuntimeCompactTapeV8
public import PCTSP.RuntimePruneV8

@[expose] public section

/-! Fixed-length labelled set masks and exact rational vector operations.
All mask scans have unary index lengths; arithmetic entries are binary
rationals. The lemmas in this file certify actual multitape runtime. -/
namespace PCTSP.RuntimeGraphOps
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut

abbrev maskPairEnc := encProd maskEnc maskEnc
abbrev graphMaskEnc := encProd netEnc maskEnc
abbrev ratListEnc := encList encRat
abbrev ratPairEnc := encProd ratListEnc ratListEnc

def maskZip (f : Bool × Bool → Bool) (a b : Mask) : Mask :=
  (List.range a.length).map fun i => f (a.getD i false,b.getD i false)

def maskOr := maskZip (fun p => p.1 || p.2)
def maskAnd := maskZip (fun p => p.1 && p.2)
def maskDiff := maskZip (fun p => p.1 && !p.2)
def maskXor := maskZip (fun p => !(decide (p.1 = p.2)))
abbrev maskCount := WTAP.Frontier.ParityCut.count
def maskSubset (a b : Mask) : Bool := decide (maskCount (maskDiff a b) = 0)
def maskDisjoint (a b : Mask) : Bool := decide (maskCount (maskAnd a b) = 0)

def maskSet (a : Mask) (i : ℕ) (s : Bool) : Mask :=
  (List.range a.length).map fun j => if decide (j = i) then s else a.getD j false
def maskInsert (a : Mask) (i : ℕ) : Mask := maskSet a i true
def maskErase (a : Mask) (i : ℕ) : Mask := maskSet a i false

def emptyMask (n : ℕ) : Mask := List.replicate n false
def fullMask (n : ℕ) : Mask := List.replicate n true
def singletonMask (n i : ℕ) : Mask := maskInsert (emptyMask n) i

def edgesBy (f : Bool × Bool → Bool) (g : Net) (s : Mask) : Mask :=
  g.2.map fun e => f (s.getD e.1.1 false,s.getD e.1.2 false)

def cutMask := edgesBy (fun p => !(decide (p.1 = p.2)))
def internalMask := edgesBy (fun p => p.1 && p.2)
def outsideMask := edgesBy (fun p => !p.1 && !p.2)
def touchMask := edgesBy (fun p => p.1 || p.2)

def ratZip (f : ℚ × ℚ → ℚ) (a b : List ℚ) : List ℚ :=
  (List.range a.length).map fun i => f (a.getD i 0,b.getD i 0)
def ratAddVec := ratZip (fun p => p.1+p.2)
def ratSubVec := ratZip (fun p => p.1-p.2)
def ratMulVec := ratZip (fun p => p.1*p.2)
def ratDivVec := ratZip (fun p => p.1/p.2)
def ratScale (q : ℚ) (a : List ℚ) : List ℚ := a.map (q*·)

def ratUpdate (a : List ℚ) (i : ℕ) (q : ℚ) : List ℚ :=
  (List.range a.length).map fun j => if decide (j = i) then q else a.getD j 0

def maskedValues (s : Mask) (a : List ℚ) : List ℚ :=
  (List.range s.length).map fun i => if s.getD i false then a.getD i 0 else 0
def maskedSum (s : Mask) (a : List ℚ) : ℚ := (maskedValues s a).sum
def cutMass (g : Net) (s : Mask) (a : List ℚ) : ℚ := maskedSum (cutMask g s) a
def ratDot (a b : List ℚ) : ℚ := (ratMulVec a b).sum

@[simp] theorem maskZip_length (f) (a b : Mask) : (maskZip f a b).length = a.length := by simp [maskZip]
@[simp] theorem maskOr_length (a b : Mask) : (maskOr a b).length = a.length := maskZip_length _ _ _
@[simp] theorem maskAnd_length (a b : Mask) : (maskAnd a b).length = a.length := maskZip_length _ _ _
@[simp] theorem maskDiff_length (a b : Mask) : (maskDiff a b).length = a.length := maskZip_length _ _ _
@[simp] theorem maskXor_length (a b : Mask) : (maskXor a b).length = a.length := maskZip_length _ _ _
@[simp] theorem maskSet_length (a : Mask) (i : ℕ) (s : Bool) : (maskSet a i s).length = a.length := by simp [maskSet]
@[simp] theorem maskInsert_length (a : Mask) (i : ℕ) : (maskInsert a i).length = a.length := maskSet_length _ _ _
@[simp] theorem maskErase_length (a : Mask) (i : ℕ) : (maskErase a i).length = a.length := maskSet_length _ _ _
@[simp] theorem emptyMask_length (n : ℕ) : (emptyMask n).length = n := by simp [emptyMask]
@[simp] theorem fullMask_length (n : ℕ) : (fullMask n).length = n := by simp [fullMask]
@[simp] theorem singletonMask_length (n i : ℕ) : (singletonMask n i).length = n := by simp [singletonMask]
@[simp] theorem edgesBy_length (f) (g : Net) (a : Mask) : (edgesBy f g a).length = g.2.length := by simp [edgesBy]
@[simp] theorem cutMask_length (g : Net) (a : Mask) : (cutMask g a).length = g.2.length := edgesBy_length _ _ _
@[simp] theorem internalMask_length (g : Net) (a : Mask) : (internalMask g a).length = g.2.length := edgesBy_length _ _ _
@[simp] theorem outsideMask_length (g : Net) (a : Mask) : (outsideMask g a).length = g.2.length := edgesBy_length _ _ _
@[simp] theorem touchMask_length (g : Net) (a : Mask) : (touchMask g a).length = g.2.length := edgesBy_length _ _ _
@[simp] theorem ratZip_length (f) (a b : List ℚ) : (ratZip f a b).length = a.length := by simp [ratZip]
@[simp] theorem ratAddVec_length (a b : List ℚ) : (ratAddVec a b).length = a.length := ratZip_length _ _ _
@[simp] theorem ratSubVec_length (a b : List ℚ) : (ratSubVec a b).length = a.length := ratZip_length _ _ _
@[simp] theorem ratMulVec_length (a b : List ℚ) : (ratMulVec a b).length = a.length := ratZip_length _ _ _
@[simp] theorem ratDivVec_length (a b : List ℚ) : (ratDivVec a b).length = a.length := ratZip_length _ _ _
@[simp] theorem ratScale_length (q : ℚ) (a : List ℚ) : (ratScale q a).length = a.length := by simp [ratScale]
@[simp] theorem ratUpdate_length (a : List ℚ) (i : ℕ) (q : ℚ) : (ratUpdate a i q).length = a.length := by simp [ratUpdate]
@[simp] theorem maskedValues_length (s : Mask) (a : List ℚ) : (maskedValues s a).length = s.length := by simp [maskedValues]

theorem maskZip_time (f : Bool × Bool → Bool) :
    ComputableInPolyTime (fun p : Mask × Mask => maskZip f p.1 p.2) maskPairEnc maskEnc := by
  let p := fst maskPairEnc encUnary
  let i := snd maskPairEnc encUnary
  have hf : ComputableInPolyTime f (encProd encBool encBool) encBool := of_finite _
  exact listTabulate ((length_list encBool).comp (fst _ _))
    (hf.comp ((listGetDWithInput p.fst' i false).prod (listGetDWithInput p.snd' i false)))

theorem maskOr_time : ComputableInPolyTime (fun p : Mask × Mask => maskOr p.1 p.2) maskPairEnc maskEnc :=
  maskZip_time _
theorem maskAnd_time : ComputableInPolyTime (fun p : Mask × Mask => maskAnd p.1 p.2) maskPairEnc maskEnc :=
  maskZip_time _
theorem maskDiff_time : ComputableInPolyTime (fun p : Mask × Mask => maskDiff p.1 p.2) maskPairEnc maskEnc :=
  maskZip_time _
theorem maskXor_time : ComputableInPolyTime (fun p : Mask × Mask => maskXor p.1 p.2) maskPairEnc maskEnc :=
  maskZip_time _
theorem maskCount_time : ComputableInPolyTime maskCount maskEnc encUnary := count_time
theorem maskSubset_time : ComputableInPolyTime (fun p : Mask × Mask => maskSubset p.1 p.2) maskPairEnc encBool :=
  (maskCount_time.comp maskDiff_time).decide_eq' (const 0)
theorem maskDisjoint_time : ComputableInPolyTime (fun p : Mask × Mask => maskDisjoint p.1 p.2) maskPairEnc encBool :=
  (maskCount_time.comp maskAnd_time).decide_eq' (const 0)

theorem maskSet_time : ComputableInPolyTime (fun p : (Mask × ℕ) × Bool => maskSet p.1.1 p.1.2 p.2)
    (encProd (encProd maskEnc encUnary) encBool) maskEnc := by
  let p := fst (encProd (encProd maskEnc encUnary) encBool) encUnary
  let j := snd (encProd (encProd maskEnc encUnary) encBool) encUnary
  let x := id' (encIn := encProd (encProd maskEnc encUnary) encBool)
  exact listTabulate ((length_list encBool).comp x.fst'.fst')
    ((j.decide_eq' p.fst'.snd').ite p.snd' (listGetDWithInput p.fst'.fst' j false))

theorem maskInsert_time : ComputableInPolyTime (fun p : Mask × ℕ => maskInsert p.1 p.2)
    (encProd maskEnc encUnary) maskEnc :=
  maskSet_time.comp (id'.prod (const true))
theorem maskErase_time : ComputableInPolyTime (fun p : Mask × ℕ => maskErase p.1 p.2)
    (encProd maskEnc encUnary) maskEnc :=
  maskSet_time.comp (id'.prod (const false))

theorem emptyMask_time : ComputableInPolyTime emptyMask encUnary maskEnc := by
  apply (listTabulate (g := fun (_ : ℕ) (_ : ℕ) => false) id' (const (encOut := encBool) false)).of_enc_eq
  intro n
  simp [emptyMask,List.map_const']
theorem fullMask_time : ComputableInPolyTime fullMask encUnary maskEnc := by
  apply (listTabulate (g := fun (_ : ℕ) (_ : ℕ) => true) id' (const (encOut := encBool) true)).of_enc_eq
  intro n
  simp [fullMask,List.map_const']
theorem singletonMask_time : ComputableInPolyTime (fun p : ℕ × ℕ => singletonMask p.1 p.2)
    (encProd encUnary encUnary) maskEnc :=
  maskInsert_time.comp ((emptyMask_time.comp (fst _ _)).prod (snd _ _))

theorem edgesBy_time (f : Bool × Bool → Bool) :
    ComputableInPolyTime (fun p : Net × Mask => edgesBy f p.1 p.2) graphMaskEnc maskEnc := by
  let p := fst graphMaskEnc edgeEnc
  let e := snd graphMaskEnc edgeEnc
  have hf : ComputableInPolyTime f (encProd encBool encBool) encBool := of_finite _
  exact mapWithInput (id' (encIn := graphMaskEnc)).fst'.snd'
    (hf.comp ((listGetDWithInput p.snd' e.fst'.fst' false).prod
      (listGetDWithInput p.snd' e.fst'.snd' false)))

theorem cutMask_time : ComputableInPolyTime (fun p : Net × Mask => cutMask p.1 p.2) graphMaskEnc maskEnc :=
  edgesBy_time _
theorem internalMask_time : ComputableInPolyTime (fun p : Net × Mask => internalMask p.1 p.2) graphMaskEnc maskEnc :=
  edgesBy_time _
theorem outsideMask_time : ComputableInPolyTime (fun p : Net × Mask => outsideMask p.1 p.2) graphMaskEnc maskEnc :=
  edgesBy_time _
theorem touchMask_time : ComputableInPolyTime (fun p : Net × Mask => touchMask p.1 p.2) graphMaskEnc maskEnc :=
  edgesBy_time _

theorem ratZip_time (f : ℚ × ℚ → ℚ) (hf : ComputableInPolyTime f (encProd encRat encRat) encRat) :
    ComputableInPolyTime (fun p : List ℚ × List ℚ => ratZip f p.1 p.2) ratPairEnc ratListEnc := by
  let p := fst ratPairEnc encUnary
  let i := snd ratPairEnc encUnary
  exact listTabulate ((length_list encRat).comp (fst _ _))
    (hf.comp ((listGetDWithInput p.fst' i 0).prod (listGetDWithInput p.snd' i 0)))

theorem ratAddVec_time : ComputableInPolyTime (fun p : List ℚ × List ℚ => ratAddVec p.1 p.2) ratPairEnc ratListEnc :=
  ratZip_time _ rat_add
theorem ratSubVec_time : ComputableInPolyTime (fun p : List ℚ × List ℚ => ratSubVec p.1 p.2) ratPairEnc ratListEnc :=
  ratZip_time _ rat_sub
theorem ratMulVec_time : ComputableInPolyTime (fun p : List ℚ × List ℚ => ratMulVec p.1 p.2) ratPairEnc ratListEnc :=
  ratZip_time _ rat_mul
theorem ratDivVec_time : ComputableInPolyTime (fun p : List ℚ × List ℚ => ratDivVec p.1 p.2) ratPairEnc ratListEnc :=
  ratZip_time _ rat_div

theorem ratScale_time : ComputableInPolyTime (fun p : ℚ × List ℚ => ratScale p.1 p.2)
    (encProd encRat ratListEnc) ratListEnc := by
  exact mapWithInput (snd _ _) (rat_mul' (fst _ _).fst' (snd _ _))

theorem ratUpdate_time : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℚ => ratUpdate p.1.1 p.1.2 p.2)
    (encProd (encProd ratListEnc encUnary) encRat) ratListEnc := by
  let p := fst (encProd (encProd ratListEnc encUnary) encRat) encUnary
  let j := snd (encProd (encProd ratListEnc encUnary) encRat) encUnary
  let x := id' (encIn := encProd (encProd ratListEnc encUnary) encRat)
  exact listTabulate ((length_list encRat).comp x.fst'.fst')
    ((j.decide_eq' p.fst'.snd').ite p.snd' (listGetDWithInput p.fst'.fst' j 0))

theorem maskedValues_time : ComputableInPolyTime (fun p : Mask × List ℚ => maskedValues p.1 p.2)
    (encProd maskEnc ratListEnc) ratListEnc := by
  let p := fst (encProd maskEnc ratListEnc) encUnary
  let j := snd (encProd maskEnc ratListEnc) encUnary
  exact listTabulate ((length_list encBool).comp (fst _ _))
    ((listGetDWithInput p.fst' j false).ite (listGetDWithInput p.snd' j 0) (const 0))
theorem maskedSum_time : ComputableInPolyTime (fun p : Mask × List ℚ => maskedSum p.1 p.2)
    (encProd maskEnc ratListEnc) encRat := rat_sum.comp maskedValues_time
theorem cutMass_time : ComputableInPolyTime (fun p : (Net × Mask) × List ℚ => cutMass p.1.1 p.1.2 p.2)
    (encProd graphMaskEnc ratListEnc) encRat :=
  maskedSum_time.comp ((cutMask_time.comp (fst _ _)).prod (snd _ _))
theorem ratDot_time : ComputableInPolyTime (fun p : List ℚ × List ℚ => ratDot p.1 p.2)
    ratPairEnc encRat := rat_sum.comp ratMulVec_time

#print axioms cutMass_time
#print axioms maskSubset_time
end PCTSP.RuntimeGraphOps
