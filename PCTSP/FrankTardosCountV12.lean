module

public import Mathlib.Data.List.GetD
public import PCTSP.FrankTardosNativeTimeV11
public import PCTSP.RuntimeRayV8
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
Weight-independent normalization for the native Frank--Tardos finder.
The integer clearing used in the original bit-time proof is a proof
device: a bounded integer grid suffices for the identical LLL call.
-/
namespace PCTSP.FrankTardos
open Finset Turing.MultiTapeTM WTAP.Frontier
set_option maxHeartbeats 1500000

def rawGrid (N : ℕ) (s : RawVec) : RawVec :=
  (List.range s.length).map (rawRound (N,s))

@[simp] theorem rawGrid_length (N : ℕ) (s : RawVec) :
    (rawGrid N s).length = s.length := by simp [rawGrid]

theorem rawRound_get (N : ℕ) (s : RawVec) (i : Fin s.length) :
    rawRound (N,s) i = rounded N (asVec s) i := by
  simp [rawRound,rounded,rawNorm_eq,asVec]

theorem rawGrid_bound (N : ℕ) {s : RawVec} (hs : 0 < rawNorm s) :
    ∀ z ∈ rawGrid N s, z.natAbs ≤ D s.length N := by
  have hn : asVec s ≠ 0 := by
    intro hz
    simp [rawNorm_eq,hz,infNorm] at hs
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have hi' := List.mem_range.mp hi
  rw [rawRound_get N s ⟨i,hi'⟩]
  exact rounded_bound hn _

theorem rawGrid_norm (N : ℕ) {s : RawVec} (hs : 0 < rawNorm s) :
    rawNorm (rawGrid N s) = D s.length N := by
  apply le_antisymm
  · apply List.foldl_max_le (Nat.zero_le _)
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact rawGrid_bound N hs z hz
  · have hd : 0 < s.length := by
      by_contra! h
      have he := List.length_eq_zero_iff.mp (by omega : s.length = 0)
      simp [rawNorm,he] at hs
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup (f := fun i : Fin s.length => (asVec s i).natAbs)
      univ ⟨⟨0,hd⟩,mem_univ _⟩
    change infNorm (asVec s) = _ at hi
    rw [← rawNorm_eq] at hi
    have hr : asVec s i = (rawNorm s : ℤ) ∨ asVec s i = -(rawNorm s : ℤ) := by omega
    have he : (rawRound (N,s) i).natAbs = D s.length N := by
      rw [rawRound_get]
      unfold rounded
      rw [← rawNorm_eq]
      rcases hr with h | h <;> rw [h]
      · rw [Int.mul_ediv_cancel _ (by omega : (rawNorm s : ℤ) ≠ 0),Int.natAbs_natCast]
      · rw [mul_neg, ← neg_mul, Int.mul_ediv_cancel _ (by omega : (rawNorm s : ℤ) ≠ 0)]
        simp
    rw [← he]
    exact List.mem_le_foldl_max (List.mem_map_of_mem (f := Int.natAbs)
      (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩))

theorem rawRound_grid (N : ℕ) (hN : 0 < N) {s : RawVec} (hs : 0 < rawNorm s)
    {i : ℕ} (hi : i < s.length) : rawRound (N,rawGrid N s) i = rawRound (N,s) i := by
  unfold rawRound
  rw [rawGrid_length,rawGrid_norm N hs,List.getD_eq_getElem _ _ (by simpa using hi)]
  have he : (rawGrid N s)[i]'(by simpa using hi) = rawRound (N,s) i := by simp [rawGrid]
  rw [he, mul_comm, Int.mul_ediv_cancel _ (by exact_mod_cast (D_pos s.length hN).ne')]
  rfl

theorem rawFind_congr {N : ℕ} {s t : RawVec} (hlen : s.length = t.length)
    (hround : ∀ i < s.length, rawRound (N,s) i = rawRound (N,t) i) :
    rawFind (N,s) = rawFind (N,t) := by
  have hb : rawBasis (N,s) = rawBasis (N,t) := by
    apply Cslib.RowTable.eq_of_wellFormed_of_entry_eq
      (Cslib.RowTable.wellFormed_tabulate _ _ _)
      (Cslib.RowTable.wellFormed_tabulate _ _ _)
    · simp [rawBasis,hlen]
    · simp [rawBasis,hlen]
    · intro i hi j hj
      change i < s.length+1 at hi
      change j < s.length+1 at hj
      -- already unfolded by the well-formedness lemma
      rw [Cslib.RowTable.entry_tabulate_of_lt _ hi hj]
      rw [Cslib.RowTable.entry_tabulate_of_lt _ (by change i < t.length+1; omega) (by change j < t.length+1; omega)]
      unfold rawBasisEntry
      simp only [hlen]
      by_cases hi0 : i = 0
      · by_cases hj0 : j = 0
        · simp [hi0,hj0]
        · simp only [hi0,hj0,if_true,if_false]
          exact hround (j-1) (by omega)
      · simp [hi0]
  have ho : ∀ j, rawOrient (N,s) j = rawOrient (N,t) j := by
    intro j
    simp only [rawOrient, rawFirst,hb]; rfl
  have hp : ∀ i < s.length, rawP (N,s) i = rawP (N,t) i := by
    intro i hi
    simp only [rawP,ho,hround i hi,hlen]
  apply Prod.ext
  · exact ho 0
  · unfold rawFind
    simp only
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range]
      exact hp i (by simpa using hi)

theorem rawFind_grid (N : ℕ) (hN : 0 < N) {s : RawVec} (hs : 0 < rawNorm s) :
    rawFind (N,rawGrid N s) = rawFind (N,s) := by
  apply rawFind_congr (rawGrid_length N s)
  intro i hi
  exact rawRound_grid N hN hs (by simpa using hi)

def ratNorm (r : List ℚ) : ℚ := (r.map abs).foldl max 0

def scaleRaw (c : ℚ) (s : RawVec) : List ℚ := s.map fun (z : ℤ) => c*(z:ℚ)

theorem ratNorm_scale (c : ℚ) (hc : 0 ≤ c) (s : RawVec) :
    ratNorm (scaleRaw c s) = c*(rawNorm s : ℚ) := by
  have h (xs : List ℤ) (a : ℕ) :
      ((scaleRaw c xs).map abs).foldl max (c*(a:ℚ)) =
      c*((((xs.map Int.natAbs).foldl (max : ℕ → ℕ → ℕ) a):ℕ):ℚ) := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      simp only [scaleRaw,List.map_cons,List.foldl_cons]
      rw [abs_mul,abs_of_nonneg hc,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,← mul_max_of_nonneg _ _ hc,← Nat.cast_max]
      exact ih _
  simpa [ratNorm,rawNorm] using h s 0

/-- Rational normalization by floor; binary-search refinement is given below. -/
def ratGrid (N : ℕ) (r : List ℚ) : RawVec :=
  r.map fun (x : ℚ) => ⌊(D r.length N:ℚ)*x / ratNorm r⌋

theorem ratGrid_scale (N : ℕ) (c : ℚ) (hc : 0 < c) (s : RawVec)
    (hs : 0 < rawNorm s) : ratGrid N (scaleRaw c s) = rawGrid N s := by
  have hc' : c ≠ 0 := hc.ne'
  have hs' : (rawNorm s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  apply List.ext_getElem
  · simp [ratGrid,scaleRaw]
  · intro j hj hk
    simp only [ratGrid,List.getElem_map,scaleRaw,List.length_map,rawGrid,List.getElem_range]
    have hj' : j < s.length := by simpa [ratGrid,scaleRaw] using hj
    change ⌊(D s.length N:ℚ)*(c*(s[j]'hj':ℚ))/(ratNorm (scaleRaw c s))⌋ = rawRound (N,s) j
    rw [ratNorm_scale c hc.le s,← List.getD_eq_getElem _ _ hj']
    have he : (D s.length N:ℚ)*(c*(s.getD j 0:ℚ))/(c*(rawNorm s:ℚ)) =
      ((D s.length N:ℤ)*s.getD j 0:ℤ)/ (rawNorm s:ℚ) := by push_cast; field_simp
    rw [he,Rat.floor_intCast_div_natCast]
    rfl

def ratCoeff (N : ℕ) (r : List ℚ) : ℤ × RawVec :=
  if ratNorm r = 0 then (0, r.map fun _ => 0) else rawFind (N,ratGrid N r)

abbrev RatState := List ℚ × RawVec

def ratStep (N : ℕ) (s : RatState) : RatState :=
  if N = 0 then s else
  let qp := ratCoeff N s.1
  let R := ratNorm s.1
  let b := base N (B s.1.length N)
  (List.zipWith (fun (r : ℚ) (p : ℤ) => (qp.1:ℚ)*r-R*(p:ℚ)) s.1 qp.2,
    List.zipWith (fun a p => (b:ℤ)*a+p) s.2 qp.2)

theorem ratCoeff_scale (N : ℕ) (hN : 0 < N) (c : ℚ) (hc : 0 < c) (s : RawVec) :
    ratCoeff N (scaleRaw c s) = rawCoeff (N,s) := by
  unfold ratCoeff rawCoeff
  rw [ratNorm_scale c hc.le s]
  by_cases hs : rawNorm s = 0
  · simp [hs,scaleRaw,zeroList,List.map_map,Function.comp_def]
  · have hs' : (rawNorm s : ℚ) ≠ 0 := by exact_mod_cast hs
    rw [if_neg hs,if_neg (mul_ne_zero hc.ne' hs'),ratGrid_scale N c hc s (Nat.pos_of_ne_zero hs)]
    exact rawFind_grid N hN (Nat.pos_of_ne_zero hs)

def scaleState (c : ℚ) (s : RawState) : RatState := (scaleRaw c s.1,s.2)

theorem ratStep_scale (N : ℕ) (c : ℚ) (hc : 0 < c) (s : RawState) :
    ratStep N (scaleState c s) = scaleState c (rawStep N s) := by
  by_cases hN : N = 0
  · simp [ratStep,rawStep,hN]
  · simp only [ratStep,rawStep,if_neg hN,scaleState]
    rw [ratCoeff_scale N (Nat.pos_of_ne_zero hN) c hc s.1,
      ratNorm_scale c hc.le s.1]
    simp only [scaleRaw,List.length_map,Prod.mk.injEq,true_and,and_true]
    rw [List.zipWith_map_left,List.map_zipWith]
    congr 1
    funext r p
    push_cast
    ring

theorem ratIter_scale (N : ℕ) (c : ℚ) (hc : 0 < c) (s : RawState) (k : ℕ) :
    (ratStep N)^[k] (scaleState c s) = scaleState c ((rawStep N)^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,ratStep_scale N c hc]

theorem scaleRaw_clear (r : List ℚ) :
    scaleRaw ((scale r : ℚ)⁻¹) (Active.clear r) = r := by
  have hp : (scale r : ℚ) ≠ 0 := by exact_mod_cast (scale_spec r).1.ne'
  apply List.ext_getElem
  · simp [scaleRaw,Active.clear]
  · intro j hj hk
    simp only [scaleRaw,List.getElem_map]
    rw [← List.getD_eq_getElem _ _ (by simpa [scaleRaw] using hj),Active.clear_get,
      List.getD_eq_getElem _ _ hk]
    field_simp

def ratInitial (r : List ℚ) : RatState := (r,r.map fun _ => 0)
def ratLoop (N : ℕ) (r : List ℚ) : RatState := (ratStep N)^[r.length] (ratInitial r)
def ratCompress (N : ℕ) (r : List ℚ) : RawVec :=
  if N ≤ 1 then r.map fun _ => 0 else (ratLoop N r).2

theorem ratInitial_clear (r : List ℚ) :
    ratInitial r = scaleState ((scale r:ℚ)⁻¹) (rawInitial (0,Active.clear r)) := by
  apply Prod.ext
  · exact (scaleRaw_clear r).symm
  · simp [ratInitial,scaleState,rawInitial,zeroList,Active.clear,List.map_map,Function.comp_def]

theorem ratCompress_eq_rawCompress (N : ℕ) (r : List ℚ) :
    ratCompress N r = rawCompress (N,Active.clear r) := by
  unfold ratCompress rawCompress
  split
  · simp [zeroList,Active.clear,List.map_map,Function.comp_def]
  · unfold ratLoop rawLoop
    have hc : 0 < (scale r:ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast (scale_spec r).1)
    rw [ratInitial_clear,ratIter_scale N _ hc]
    simp [scaleState,rawInitial,Active.clear]

def rationalFTAll (x : RuntimeStrong.FTInput) : List ℚ :=
  (ratCompress x.1 (x.2.1++x.2.2)).map fun z : ℤ => (z:ℚ)

def rationalFT (x : RuntimeStrong.FTInput) : RuntimeStrong.Weights :=
  ((rationalFTAll x).take x.2.1.length,(rationalFTAll x).drop x.2.1.length)

theorem rationalFT_eq_nativeCompress (x : RuntimeStrong.FTInput) :
    rationalFT x = nativeCompress x := by
  rw [nativeCompress_eq_rawFT]
  simp [rationalFT,rawFT,rationalFTAll,ratCompress_eq_rawCompress,rawFTAll,rawFTInput]

theorem ratNorm_nonneg (r : List ℚ) : 0 ≤ ratNorm r := List.le_foldl_max_self _ _

theorem abs_le_ratNorm (r : List ℚ) {x : ℚ} (hx : x ∈ r) : |x| ≤ ratNorm r :=
  List.mem_le_foldl_max (List.mem_map_of_mem (f := abs) hx)

theorem ratGrid_bound (N : ℕ) {r : List ℚ} (hr : 0 < ratNorm r) :
    ∀ z ∈ ratGrid N r, z.natAbs ≤ D r.length N := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  have h := abs_le_ratNorm r hx
  have hD : 0 ≤ (D r.length N:ℚ) := by positivity
  have h1 := (div_le_iff₀ hr).mpr (mul_le_mul_of_nonneg_left (le_trans (le_abs_self x) h) hD)
  have h2 := (le_div_iff₀ hr).mpr (show -(D r.length N:ℚ)*ratNorm r ≤ (D r.length N:ℚ)*x from by
    have hh := mul_le_mul_of_nonneg_left (neg_le.mpr ((neg_le_abs x).trans h)) hD
    linarith)
  have hi1 := Int.floor_le_floor h1
  have hi2 := Int.floor_le_floor h2
  simp at hi1
  rw [← Int.cast_natCast,← Int.cast_neg,Int.floor_intCast] at hi2
  simp only [Int.cast_natCast] at hi2
  omega

/-- Shift the signed grid interval to natural endpoints. The upper endpoint
is excluded from the grid, so it fails the test even at the positive norm. -/
def gridTest (D : ℕ) (R x : ℚ) (j : ℕ) : Bool :=
  decide (((j:ℚ)-(D:ℚ))*R ≤ (D:ℚ)*x)

def gridSearchFuel (f D : ℕ) (R x : ℚ) : ℤ × ℕ :=
  let b := ActiveJoin.bisect (gridTest D R x) f 0 (2*D+1)
  ((b.1:ℤ)-(D:ℤ),b.2)

theorem gridSearchFuel_spec (f D : ℕ) {R x : ℚ} (hR : 0 < R) (hx : |x| ≤ R)
    (hf : (2*D+1).size ≤ f) :
    (gridSearchFuel f D R x).1 = ⌊(D:ℚ)*x/R⌋ ∧
    (gridSearchFuel f D R x).2 = f := by
  have hD : 0 ≤ (D:ℚ) := by positivity
  have hl : gridTest D R x 0 = true := by
    simp [gridTest]
    have hh := mul_le_mul_of_nonneg_left (neg_le.mpr ((neg_le_abs x).trans hx)) hD
    linarith
  have hh : gridTest D R x (2*D+1) = false := by
    simp [gridTest]
    push_cast
    have h := mul_le_mul_of_nonneg_left ((le_abs_self x).trans hx) hD
    nlinarith
  obtain ⟨a,b,c,e,hf'⟩ := ActiveJoin.bisect_spec (gridTest D R x) f
    0 (2*D+1) hl hh (by omega) (by simpa using (Nat.lt_size_self (2*D+1)).le.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hf))
  refine ⟨?_,hf'⟩
  symm
  apply Int.floor_eq_iff.mpr
  have h1 : (((ActiveJoin.bisect (gridTest D R x) f 0 (2*D+1)).1:ℚ)-(D:ℚ))*R
      ≤ (D:ℚ)*x := by simpa [gridTest] using c
  have h2 : (D:ℚ)*x <
      (((ActiveJoin.bisect (gridTest D R x) f 0 (2*D+1)).1:ℚ)+1-(D:ℚ))*R := by
    simpa [gridTest, Nat.cast_add] using e
  constructor
  · simp only [gridSearchFuel,Int.cast_sub,Int.cast_natCast]
    exact (le_div_iff₀ hR).mpr h1
  · simp only [gridSearchFuel,Int.cast_sub,Int.cast_natCast,Int.cast_add,Int.cast_one]
    apply (div_lt_iff₀ hR).mpr
    convert h2 using 1 <;> ring

def gridSearch (D : ℕ) (R x : ℚ) : ℤ × ℕ :=
  gridSearchFuel (2*D+1).size D R x

theorem gridSearch_spec (D : ℕ) {R x : ℚ} (hR : 0 < R) (hx : |x| ≤ R) :
    (gridSearch D R x).1 = ⌊(D:ℚ)*x/R⌋ ∧
    (gridSearch D R x).2 = (2*D+1).size :=
  gridSearchFuel_spec _ _ hR hx le_rfl

def ratGridSearch (N : ℕ) (r : List ℚ) : RawVec :=
  r.map fun x => (gridSearch (D r.length N) (ratNorm r) x).1

theorem ratGridSearch_eq (N : ℕ) {r : List ℚ} (hr : 0 < ratNorm r) :
    ratGridSearch N r = ratGrid N r := by
  apply List.ext_getElem
  · simp [ratGridSearch,ratGrid]
  · intro j hj hk
    simp only [ratGridSearch,ratGrid,List.getElem_map]
    exact (gridSearch_spec _ hr (abs_le_ratNorm r (List.getElem_mem _))).1

def gridWidth (d N : ℕ) : ℕ := (d+1)*(2+N+d)

theorem D_gridWidth (d N : ℕ) : D d N ≤ 2^gridWidth d N := by
  have hH : H d N ≤ 2^(2+N+d) := by
    unfold H
    rw [pow_add,pow_add]
    norm_num
    exact Nat.lt_two_pow_self.le
  calc
    D d N = (H d N)^(d+1) := by simp [D,K,pow_succ,mul_comm]
    _ ≤ (2^(2+N+d))^(d+1) := Nat.pow_le_pow_left hH _
    _ = _ := by rw [← pow_mul,gridWidth,mul_comm]

theorem gridSearch_count_bound (d N : ℕ) :
    (2*D d N+1).size ≤ gridWidth d N+2 := by
  have h := D_gridWidth d N
  apply Nat.size_le.mpr
  rw [show gridWidth d N + 2 = gridWidth d N + 1 + 1 by omega, pow_succ,pow_succ]
  have hp : 0 < (2:ℕ)^gridWidth d N := by positivity
  omega

theorem ratGrid_input_bound (N : ℕ) {r : List ℚ} (hr : 0 < ratNorm r) :
    (rawInputEnc (N, ratGrid N r)).length ≤
    2*(N+1) + r.length*(2*(gridWidth r.length N+2)+1)+1 := by
  have h := length_encList_le encIntBin (ratGrid N r) (b:=gridWidth r.length N+2) (by
    intro z hz
    exact RuntimeWalkSpec.int_bits ((ratGrid_bound N hr z hz).trans (D_gridWidth r.length N)))
  have hh : (rawVecEnc (ratGrid N r)).length ≤ r.length*(2*(gridWidth r.length N+2)+1) := by
    simpa [ratGrid] using h
  change (encProd encUnary rawVecEnc (N,ratGrid N r)).length ≤ _
  rw [length_encProd]
  simp only [encUnary_apply,List.length_replicate]
  omega

#print axioms ratGrid_input_bound
#print axioms gridSearch_spec
#print axioms rationalFT_eq_nativeCompress
#print axioms rawFind_grid
#print axioms ratGrid_scale
end PCTSP.FrankTardos
