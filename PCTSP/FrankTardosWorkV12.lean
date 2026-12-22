module

public import PCTSP.FrankTardosCountV12
public import PCTSP.RuntimeBoundedMachineV12
public import PCTSP.RuntimeCodecWorkV12
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode

@[expose] public section

/-! A counted rational compression loop. Large rational weights are
only compared, multiplied, added, and subtracted. The bit machine sees
only bounded grid integers. -/
namespace PCTSP.FrankTardos
open Turing.MultiTapeTM WTAP.Frontier ExecutableGrowthV8.Counted
open Cslib.Encoding RuntimeCodecWork
set_option maxHeartbeats 1500000

abbrev FinderOutput := ℤ × RawVec
abbrev finderOutEnc := encProd encIntBin rawVecEnc

def decodeFinder (w : List Bool) : FinderOutput :=
  (decodeIntBin (undelimit w),(frames (dropDelimited w)).map decodeIntBin)

theorem decodeFinder_enc (z : FinderOutput) : decodeFinder (finderOutEnc z) = z := by
  rcases z with ⟨q,p⟩
  change (decodeIntBin (undelimit (delimit (encIntBin q) ++ rawVecEnc p)),
    (frames (dropDelimited (delimit (encIntBin q) ++ rawVecEnc p))).map decodeIntBin) = (q,p)
  simp only [undelimit_delimit_append, dropDelimited_delimit_append,decodeIntBin_encIntBin,frames_encList,List.map_map,Function.comp_def]
  simp only [decodeIntBin_encIntBin,List.map_id']

/-- A conservative charge for parsing each frame and its little-endian
integer digits by binary Horner evaluation. There are at most |w|+1
frames, each of length at most |w|; the framing scan and integer fold
use a fixed number of list actions and arithmetic operations per bit.
The quadratic bound permits repeated scans rather than requiring a
streaming parser. -/
def decodeFinderW (w : List Bool) : Work FinderOutput :=
  let a := frameW w
  let q := intW a.val.1
  let ps := intListW a.val.2
  ⟨(q.val,ps.val),a.steps+q.steps+ps.steps+2⟩

theorem decodeFinderW_spec (w : List Bool) :
    (decodeFinderW w).val = decodeFinder w ∧
    (decodeFinderW w).steps ≤ 16*(w.length+1)^2 := by
  have ha := frameW_spec w
  have hq := intW_spec (frameW w).val.1
  have hp := intListW_spec (frameW w).val.2
  constructor
  · change ((intW (frameW w).val.1).val,(intListW (frameW w).val.2).val) = decodeFinder w
    rw [hq.1,hp.1,ha.1]
    rfl
  · have h1 := ha.2.1
    have h2 := ha.2.2
    have h3 := hq.2
    have h4 := hp.2
    have h5 : (frameW w).val.2.length ≤ w.length := by
      rw [ha.1]
      exact Cslib.Encoding.length_dropDelimited_le w
    have h6 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (show (frameW w).val.2.length+1 ≤ w.length+1 by omega) 2)
    simp only [decodeFinderW]
    calc
      _ ≤ 3*w.length+1+3*w.length+4+8*(w.length+1)^2+2 := by omega
      _ ≤ 16*(w.length+1)^2 := by nlinarith


def gridInputCap (d N : ℕ) := 2*(N+1) + d*(2*(gridWidth d N+2)+1)+1

theorem rawGridSearch_input_bound (N : ℕ) {r : List ℚ} (h : 0 < ratNorm r) :
    (rawInputEnc (N, ratGridSearch N r)).length ≤ gridInputCap r.length N := by
  rw [ratGridSearch_eq N h]
  exact ratGrid_input_bound N h

/-- Count a finder invocation on the bounded grid. The extra linear
charge covers constructing the binary input tape (each bit of the
integer magnitudes requires a quotient/parity step on a small
integer, one tag, and a list cell). -/
theorem exists_countedFinder :
    ∃ (findW : RawInput → ℕ → Work FinderOutput) (C e : ℕ),
      ∀ a l, (rawInputEnc a).length ≤ l →
        (findW a l).val = rawFind a ∧
        (findW a l).steps ≤ C*(l+1)^e+C*(l+1) := by
  obtain ⟨sim,c,d,hs⟩ := RuntimeBoundedMachine.exists_replay rawFind_time
  let f (a : RawInput) (l : ℕ) : Work FinderOutput :=
    let b := sim a l
    let z := decodeFinderW b.val
    ⟨z.val, 8*((rawInputEnc a).length+1)+b.steps+z.steps⟩
  refine ⟨f,16*(c+1)^2+8+c,2*d,?_⟩
  intro a l hl
  obtain ⟨hv,ht,ho⟩ := hs a l hl
  constructor
  · change (decodeFinderW (sim a l).val).val = rawFind a
    rw [hv,(decodeFinderW_spec _).1]
    exact decodeFinder_enc _
  · change 8*((rawInputEnc a).length+1)+(sim a l).steps+(decodeFinderW (sim a l).val).steps ≤ _
    rw [hv]
    have hdec := (decodeFinderW_spec (finderOutEnc (rawFind a))).2
    have h1 : (l+1)^d ≤ (l+1)^(2*d) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ (l+1)^d := Nat.succ_le_of_lt (by positivity)
    have h3 : ((finderOutEnc (rawFind a)).length+1) ≤ (c+1)*(l+1)^d := by
      change (finderOutEnc (rawFind a)).length ≤ c*(l+1)^d at ho
      nlinarith only [ho,h2]
    have h4 : (((finderOutEnc (rawFind a)).length+1)^2) ≤ (c+1)^2*(l+1)^(2*d) := by
      calc
        _ ≤ ((c+1)*(l+1)^d)^2 := Nat.pow_le_pow_left h3 _
        _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm d 2]
    have h5 := Nat.mul_le_mul_left c h1
    have h6 := Nat.mul_le_mul_left 16 h4
    have h7 := Nat.mul_le_mul_left 8 (show (rawInputEnc a).length+1 ≤ l+1 by omega)
    change 8*((rawInputEnc a).length+1)+(sim a l).steps+(decodeFinderW (finderOutEnc (rawFind a))).steps ≤ _
    calc
      _ ≤ 8*(l+1)+(c*(l+1)^(2*d)+c*(l+1))+16*((c+1)^2*(l+1)^(2*d)) := by omega
      _ ≤ _ := by
        rw [show 8*(l+1)+(c*(l+1)^(2*d)+c*(l+1))+16*((c+1)^2*(l+1)^(2*d)) =
          (16*(c+1)^2+c)*(l+1)^(2*d)+(8+c)*(l+1) by ring]
        gcongr <;> omega

theorem rawFind_length (a : RawInput) : (rawFind a).2.length = a.2.length := by simp [rawFind]

theorem ratCoeff_length (N : ℕ) (r : List ℚ) : (ratCoeff N r).2.length = r.length := by
  unfold ratCoeff
  split
  · simp
  · simp [rawFind_length,ratGrid]

theorem ratStep_length (N : ℕ) (s : RatState) : (ratStep N s).1.length = s.1.length := by
  unfold ratStep
  split
  · rfl
  · simp [List.length_zipWith,ratCoeff_length]

theorem ratStep_acc_length (N : ℕ) (s : RatState) (h : s.2.length = s.1.length) :
    (ratStep N s).2.length = s.1.length := by
  unfold ratStep
  split
  · exact h
  · simp [List.length_zipWith,ratCoeff_length,h]

def gridW (N : ℕ) (r : List ℚ) (R : ℚ) : Work RawVec :=
  let D0 := D r.length N
  let f := gridWidth r.length N+2
  mapRows (fun (x : ℚ) => let z := gridSearchFuel f D0 R x
                         ⟨z.1,8*z.2+5⟩) r

theorem gridW_spec (N : ℕ) (r : List ℚ) (h : 0 < ratNorm r) :
    (gridW N r (ratNorm r)).val = ratGrid N r ∧
    (gridW N r (ratNorm r)).steps ≤ r.length*(8*(gridWidth r.length N+2)+6) := by
  have hspec (x : ℚ) (hx : x ∈ r) :=
    gridSearchFuel_spec (gridWidth r.length N+2) (D r.length N) h (abs_le_ratNorm r hx)
      (gridSearch_count_bound r.length N)
  constructor
  · rw [gridW,mapRows_val]
    apply List.ext_getElem
    · simp [ratGrid]
    · intro j hj hk
      simp only [ratGrid,List.getElem_map]
      exact (hspec _ (List.getElem_mem _)).1
  · exact mapRows_bound _ _ _ (by
      intro x hx
      simp only [(hspec x hx).2]
      exact le_rfl)

/-- Count norm/constant setup and the arithmetic updates, using the
normalized grid finder once. Every rational residual update needs two
multiplications and a subtraction; every accumulator update needs a
multiplication and addition. Construct H,K,D,B,base by at most 2d+10
arithmetic operations using successive multiplication. Fixed fuel uses
d,N only, avoiding any extraction from the weight magnitudes. -/
def stepW (findW : RawInput → ℕ → Work FinderOutput) (N : ℕ) (s : RatState) : Work RatState :=
  if N = 0 then ⟨s,1⟩ else
  let R := ratNorm s.1
  let d := s.1.length
  let b := base N (B d N)
  let qpW : Work FinderOutput :=
    if R = 0 then ⟨(0,s.1.map fun _ => 0),d+1⟩ else
    let t := gridW N s.1 R
    let z := findW (N,t.val) (gridInputCap d N)
    ⟨z.val,t.steps+z.steps+1⟩
  let qp := qpW.val
  ⟨(List.zipWith (fun (r : ℚ) (p : ℤ) => (qp.1:ℚ)*r-R*(p:ℚ)) s.1 qp.2,
    List.zipWith (fun a p => (b:ℤ)*a+p) s.2 qp.2),
    qpW.steps+20*(d+1)⟩

def stepCap (C e d N : ℕ) : ℕ :=
  21*(d+1)+d*(8*(gridWidth d N+2)+6)+C*(gridInputCap d N+1)^e+C*(gridInputCap d N+1)

theorem stepW_spec {findW : RawInput → ℕ → Work FinderOutput} {C e : ℕ}
    (hfind : ∀ a l, (rawInputEnc a).length ≤ l →
      (findW a l).val = rawFind a ∧
      (findW a l).steps ≤ C*(l+1)^e+C*(l+1))
    (N : ℕ) (s : RatState) :
    (stepW findW N s).val = ratStep N s ∧
    (stepW findW N s).steps ≤ stepCap C e s.1.length N := by
  by_cases hn : N = 0
  · simp [stepW,ratStep,hn,stepCap]
    omega
  by_cases h : ratNorm s.1 = 0
  · simp only [stepW,ratStep,hn,if_false,ratCoeff,h,if_true]
    constructor
    · trivial
    · unfold stepCap
      omega
  · have hh : 0 < ratNorm s.1 := lt_of_le_of_ne (ratNorm_nonneg _) (Ne.symm h)
    have hg := gridW_spec N s.1 hh
    have hl := ratGrid_input_bound N hh
    rw [← hg.1] at hl
    have hz := hfind (N,(gridW N s.1 (ratNorm s.1)).val) (gridInputCap s.1.length N) hl
    simp only [stepW,ratStep,hn,if_false,ratCoeff,h,if_false]
    rw [hz.1,hg.1]
    constructor
    · rfl
    · unfold stepCap at *
      rw [hg.1] at hz
      omega

def iterateW (findW : RawInput → ℕ → Work FinderOutput) (N : ℕ) (s : RatState) : ℕ → Work RatState
  | 0 => ⟨s,0⟩
  | k+1 =>
    let a := iterateW findW N s k
    let b := stepW findW N a.val
    ⟨b.val,a.steps+b.steps⟩

theorem iterateW_spec {findW : RawInput → ℕ → Work FinderOutput} {C e : ℕ}
    (hfind : ∀ a l, (rawInputEnc a).length ≤ l →
      (findW a l).val = rawFind a ∧
      (findW a l).steps ≤ C*(l+1)^e+C*(l+1))
    (N : ℕ) (s : RatState) (k : ℕ) :
    (iterateW findW N s k).val = (ratStep N)^[k] s ∧
    (iterateW findW N s k).val.1.length = s.1.length ∧
    (iterateW findW N s k).steps ≤ k*(stepCap C e s.1.length N) := by
  induction k with
  | zero => simp [iterateW]
  | succ k ih =>
    have h := stepW_spec hfind N (iterateW findW N s k).val
    constructor
    · simp only [iterateW,Function.iterate_succ_apply']
      rw [h.1,ih.1]
    constructor
    · simp only [iterateW,h.1,ratStep_length,ih.2.1]
    · simp only [iterateW]
      rw [Nat.add_mul]
      have h' := h.2
      rw [ih.2.1] at h'
      omega

def compressW (findW : RawInput → ℕ → Work FinderOutput) (x : RuntimeStrong.FTInput)
    : Work RuntimeStrong.Weights :=
  let rs := x.2.1++x.2.2
  let a : Work RawVec := if x.1 ≤ 1 then ⟨rs.map (fun _ => (0:ℤ)),rs.length+1⟩ else
    let w := iterateW findW x.1 (ratInitial rs) rs.length
    ⟨w.val.2,w.steps+rs.length+1⟩
  let ys := a.val.map fun z : ℤ => (z:ℚ)
  ⟨(ys.take x.2.1.length,ys.drop x.2.1.length),a.steps+4*rs.length+1⟩

theorem compressW_spec {findW : RawInput → ℕ → Work FinderOutput} {C e : ℕ}
    (hfind : ∀ a l, (rawInputEnc a).length ≤ l →
      (findW a l).val = rawFind a ∧
      (findW a l).steps ≤ C*(l+1)^e+C*(l+1))
    (x : RuntimeStrong.FTInput) :
    (compressW findW x).val = nativeCompress x ∧
    (compressW findW x).steps ≤
      (x.2.1++x.2.2).length*(stepCap C e (x.2.1++x.2.2).length x.1)+5*(x.2.1++x.2.2).length+2 := by
  let rs := x.2.1++x.2.2
  have h := iterateW_spec hfind x.1 (ratInitial rs) rs.length
  have h₀ : (ratInitial rs).1.length = rs.length := rfl
  rw [h₀] at h
  rw [← rationalFT_eq_nativeCompress]
  by_cases hx : x.1 ≤ 1
  · simp [compressW,rationalFT,rationalFTAll,ratCompress,hx]
    omega
  · have ht := h.2.2
    change (iterateW findW x.1 (ratInitial rs) rs.length).steps ≤ _ at ht
    simp only [compressW,hx,if_false]
    constructor
    · simp only [rationalFT,rationalFTAll,ratCompress,hx,if_false,ratLoop]
      exact congrArg (fun z : RatState => ((z.2.map (fun a : ℤ => (a:ℚ))).take x.2.1.length,
        (z.2.map (fun a : ℤ => (a:ℚ))).drop x.2.1.length)) h.1
    · change (iterateW findW x.1 (ratInitial rs) rs.length).steps+rs.length+1+4*rs.length+1 ≤ _
      change _ ≤ rs.length * stepCap C e rs.length x.1 + 5*rs.length+2
      omega

theorem exists_countedCompress :
    ∃ (compress : RuntimeStrong.FTInput → Work RuntimeStrong.Weights) (C e : ℕ),
      ∀ x, (compress x).val = nativeCompress x ∧
        (compress x).steps ≤
          (x.2.1++x.2.2).length*(stepCap C e (x.2.1++x.2.2).length x.1)+5*(x.2.1++x.2.2).length+2 := by
  obtain ⟨findW,C,e,h⟩ := exists_countedFinder
  exact ⟨compressW findW,C,e,compressW_spec h⟩

#print axioms exists_countedCompress
#print axioms exists_countedFinder
end PCTSP.FrankTardos
