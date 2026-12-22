module

public import Mathlib.Data.List.GetD
public import PCTSP.FrankTardosFinderTimeV11
public import PCTSP.RuntimeWalkSpecV8

@[expose] public section

namespace PCTSP.FrankTardos
open Finset Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1500000

abbrev RawState := RawVec × RawVec
abbrev rawStateEnc := encProd rawVecEnc rawVecEnc
abbrev rawStepEnc := encProd encUnary rawStateEnc

def zeroList (rs : RawVec) : RawVec := rs.map fun _ => 0
def rawCoeff (x : RawInput) : ℤ × RawVec :=
  if rawNorm x.2 = 0 then (0,zeroList x.2) else rawFind x
def rawStep (N : ℕ) (s : RawState) : RawState :=
  if N = 0 then s else
  let qp := rawCoeff (N,s.1)
  let R := rawNorm s.1
  let b := base N (B s.1.length N)
  (List.zipWith (fun r p => qp.1*r-(R:ℤ)*p) s.1 qp.2,
    List.zipWith (fun a p => (b:ℤ)*a+p) s.2 qp.2)

def packed {d : ℕ} (r a : ZVec d) : RawState := (List.ofFn r,List.ofFn a)
def coeff {d : ℕ} (N : ℕ) (r : ZVec d) : ℤ × ZVec d :=
  if r = 0 then (0,0) else find N r
def typedStep {d : ℕ} (N : ℕ) (s : ZVec d × ZVec d) : ZVec d × ZVec d :=
  let qp := coeff N s.1
  (residual qp.1 s.1 qp.2, fun i => (base N (B d N):ℤ)*s.2 i+qp.2 i)

theorem asVec_ofFn_get {d : ℕ} (r : ZVec d) (i : Fin ((List.ofFn r).length)) :
    asVec (List.ofFn r) i = r (Fin.cast List.length_ofFn i) := by
  unfold asVec
  rw [List.getD_eq_getElem _ _ i.isLt,List.getElem_ofFn]
  rfl

theorem rawNorm_ofFn {d : ℕ} (r : ZVec d) : rawNorm (List.ofFn r) = infNorm r := by
  rw [rawNorm_eq]
  apply le_antisymm
  · exact infNorm_le _ _ fun i => by rw [asVec_ofFn_get]; exact coord_le_inf r _
  · exact infNorm_le _ _ fun i => by
      have hh := coord_le_inf (asVec (List.ofFn r)) (Fin.cast List.length_ofFn.symm i)
      rwa [asVec_ofFn_get,Fin.cast_cast,Fin.cast_eq_self] at hh

theorem find_ofFn_aux {d k : ℕ} (h : k = d) (N : ℕ) (r : ZVec d) :
    ((find N (fun i : Fin k => r (Fin.cast h i))).1,List.ofFn (find N (fun i : Fin k => r (Fin.cast h i))).2) =
      ((find N r).1,List.ofFn (find N r).2) := by
  subst k
  rfl

theorem find_ofFn {d : ℕ} (N : ℕ) (r : ZVec d) :
    rawFind (N,List.ofFn r) = ((find N r).1,List.ofFn (find N r).2) := by
  rw [rawFind_eq]
  change ((find N (asVec (List.ofFn r))).1,List.ofFn (find N (asVec (List.ofFn r))).2) = _
  rw [show asVec (List.ofFn r) = fun i => r (Fin.cast List.length_ofFn i) from funext (asVec_ofFn_get r)]
  exact find_ofFn_aux List.length_ofFn N r

theorem rawCoeff_eq {d : ℕ} (N : ℕ) (r : ZVec d) :
    rawCoeff (N,List.ofFn r) = ((coeff N r).1,List.ofFn (coeff N r).2) := by
  unfold rawCoeff coeff
  rw [rawNorm_ofFn]
  by_cases hr : r = 0
  · simp [hr,zeroList,infNorm,List.map_ofFn,Function.comp_def]
    exact (List.ofFn_const d (0:ℤ)).symm
  · have hh := infNorm_pos hr
    rw [if_neg hh.ne',if_neg hr,find_ofFn]

theorem rawStep_pack {d N : ℕ} (hN : 0 < N) (r a : ZVec d) :
    rawStep N (packed r a) = packed (typedStep N (r,a)).1 (typedStep N (r,a)).2 := by
  unfold rawStep
  rw [if_neg hN.ne']
  simp only [packed,rawCoeff_eq,rawNorm_ofFn,List.length_ofFn,typedStep,residual]
  congr 1 <;> rw [List.ofFn_eq_map,List.ofFn_eq_map,List.zipWith_map,List.zipWith_self,← List.ofFn_eq_map]
  rfl

@[local fun_prop] theorem zeroList_time : ComputableInPolyTime zeroList rawVecEnc rawVecEnc :=
  .map (const 0)
@[local fun_prop] theorem rawCoeff_time : ComputableInPolyTime rawCoeff rawInputEnc (encProd encIntBin rawVecEnc) :=
  ((rawNorm_time.comp (snd _ _)).decide_eq' (const 0)).ite_decide ((const 0).prod (zeroList_time.comp (snd _ _))) rawFind_time

@[local fun_prop] theorem rawStep_time : ComputableInPolyTime (fun x : ℕ × RawState => rawStep x.1 x.2) rawStepEnc rawStateEnc := by
  let x := id' (encIn := rawStepEnc)
  have inp := x.fst'.prod x.snd'.fst'
  have qp := rawCoeff_time.comp inp
  have R := intBin_natCast.comp (rawNorm_time.comp x.snd'.fst')
  have b := intBin_natCast.comp (base_time.comp inp)
  have t₁ : ComputableInPolyTime (fun z : (ℕ × RawState) × (ℤ × ℤ) =>
      (rawCoeff (z.1.1,z.1.2.1)).1*z.2.1-(rawNorm z.1.2.1:ℤ)*z.2.2)
      (encProd rawStepEnc (encProd encIntBin encIntBin)) encIntBin := by
    exact intBin_sub' (intBin_mul' (qp.fst'.comp (fst _ _)) (snd _ _).fst')
      (intBin_mul' (R.comp (fst _ _)) (snd _ _).snd')
  have t₂ : ComputableInPolyTime (fun z : (ℕ × RawState) × (ℤ × ℤ) =>
      (base z.1.1 (B z.1.2.1.length z.1.1):ℤ)*z.2.1+z.2.2)
      (encProd rawStepEnc (encProd encIntBin encIntBin)) encIntBin :=
    intBin_add' (intBin_mul' (b.comp (fst _ _)) (snd _ _).fst') (snd _ _).snd'
  have run := (mapWithInput (f := fun z p => (rawCoeff (z.1,z.2.1)).1*p.1-(rawNorm z.2.1:ℤ)*p.2) ((zip encIntBin encIntBin).comp (x.snd'.fst'.prod qp.snd')) t₁).prod
    (mapWithInput (f := fun z p => (base z.1 (B z.2.1.length z.1):ℤ)*p.1+p.2) ((zip encIntBin encIntBin).comp (x.snd'.snd'.prod qp.snd')) t₂)
  apply (x.fst'.decide_eq' (const 0)).ite_decide x.snd' run |>.of_enc_eq
  intro z
  simp [rawStep,List.map_zip_eq_zipWith]
  constructor <;> rfl

theorem compress_zero {d : ℕ} (N k : ℕ) :
    compress N (B d N) (find N) k (0:ZVec d) = 0 := by
  cases k <;> simp [compress]

theorem typedStep_res_bound {d N : ℕ} (hN : 0 < N) (r a : ZVec d) :
    infNorm (typedStep N (r,a)).1 ≤ infNorm r := by
  by_cases hr : r = 0
  · simp [hr,typedStep,coeff,residual,infNorm]
  · have h := (find_good hN hr).2.2.1
    unfold typedStep coeff
    rw [if_neg hr]
    exact infNorm_le _ _ fun i => by
      have hh := h i
      exact (by simpa using Nat.mul_le_mul_right (residual (find N r).1 r (find N r).2 i).natAbs hN : _ ≤ N * _).trans hh

theorem typedIter_acc {d N : ℕ} (k : ℕ) (r a : ZVec d) :
    ((typedStep N)^[k] (r,a)).2 =
      fun i => (base N (B d N):ℤ)^k * a i + compress N (B d N) (find N) k r i := by
  induction k generalizing r a with
  | zero => simp [compress]
  | succ k ih =>
    rw [Function.iterate_succ_apply,ih]
    by_cases hr : r = 0
    · simp [typedStep,coeff,hr,residual,compress_zero,pow_succ]
      rw [show residual (0:ℤ) (0:ZVec d) 0 = 0 from funext (fun i => by simp [residual]) ,compress_zero]
      funext i
      simp <;> ring
    · simp only [typedStep,coeff,hr,if_false,compress,pow_succ]
      funext i
      ring

theorem typedIter_res_bound {d N : ℕ} (hN : 0 < N) (r a : ZVec d) (k : ℕ) :
    infNorm ((typedStep N)^[k] (r,a)).1 ≤ infNorm r := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (typedStep_res_bound hN _ _).trans ih

theorem rawIter_pack {d N : ℕ} (hN : 0 < N) (r a : ZVec d) (k : ℕ) :
    (rawStep N)^[k] (packed r a) =
      packed ((typedStep N)^[k] (r,a)).1 ((typedStep N)^[k] (r,a)).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,rawStep_pack hN]

def rawInitial (x : RawInput) : RawState := (x.2,zeroList x.2)
def rawLoop (x : RawInput) : RawState := (rawStep x.1)^[x.2.length] (rawInitial x)
def rawCompress (x : RawInput) : RawVec :=
  if x.1 ≤ 1 then zeroList x.2 else (rawLoop x).2

theorem rawInitial_pack (x : RawInput) : rawInitial x = packed (asVec x.2) 0 := by
  have h : x.2 = List.ofFn (asVec x.2) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn,asVec]
      rw [List.getD_eq_getElem _ _ hi]
  apply Prod.ext
  · exact h
  · unfold rawInitial packed zeroList
    rw [List.ofFn_eq_map]
    simp
    exact (List.ofFn_const x.2.length (0:ℤ)).symm

theorem rawCompress_eq (x : RawInput) : rawCompress x = List.ofFn (compressVec (@find) x.1 (asVec x.2)) := by
  by_cases hn : x.1 ≤ 1
  · rw [rawCompress,if_pos hn,compressVec,if_pos hn]
    exact congrArg Prod.snd (rawInitial_pack x)
  · rw [rawCompress,if_neg hn,compressVec,if_neg hn,rawLoop,rawInitial_pack,
      rawIter_pack (by omega : 0 < x.1),typedIter_acc]
    simp [packed]


def rawWidth (x : RawInput) : ℕ :=
  (encNat (rawNorm x.2)).length + x.2.length * (encNat (base x.1 (B x.2.length x.1))).length
def rawCap (x : RawInput) : ℕ := 3 * x.2.length * (2*(rawWidth x+2)+1)+1

theorem rawWidth_poly : PolyBounded (fun x : RawInput => (rawInputEnc x).length) rawWidth :=
  (rawNorm_time.comp (snd encUnary rawVecEnc)).polyBounded_length.add
    (((length_list encIntBin).comp (snd encUnary rawVecEnc)).polyBounded.mul base_time.polyBounded_length)

theorem rawCap_poly : PolyBounded (fun x : RawInput => (rawInputEnc x).length) rawCap :=
  (((PolyBounded.const 3).mul ((length_list encIntBin).comp (snd encUnary rawVecEnc)).polyBounded).mul
    (((PolyBounded.const 2).mul (rawWidth_poly.add (.const 2))).add (.const 1))).add (.const 1)

theorem nat_bit_bound (a : ℕ) : a ≤ 2^(encNat a).length := by
  rw [length_encNat_eq_size]
  exact (Nat.lt_size_self a).le

theorem inputNorm_bound (x : RawInput) : infNorm (asVec x.2) ≤ 2^rawWidth x := by
  rw [← rawNorm_eq]
  exact (nat_bit_bound _).trans (Nat.pow_le_pow_right (by decide) (by unfold rawWidth; omega))

theorem base_pow_bound (x : RawInput) {k : ℕ} (hk : k ≤ x.2.length) :
    base x.1 (B x.2.length x.1)^k ≤ 2^rawWidth x := by
  calc
    _ ≤ (2^(encNat (base x.1 (B x.2.length x.1))).length)^k := Nat.pow_le_pow_left (nat_bit_bound _) _
    _ = 2^((encNat (base x.1 (B x.2.length x.1))).length*k) := by rw [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      unfold rawWidth
      nlinarith only [Nat.mul_le_mul_left ((encNat (base x.1 (B x.2.length x.1))).length) hk])

theorem packed_bits {d : ℕ} (r a : ZVec d) {f : ℕ}
    (hr : infNorm r ≤ 2^f) (ha : infNorm a ≤ 2^f) :
    (rawStateEnc (packed r a)).length ≤ 3*d*(2*(f+2)+1)+1 := by
  have hlist (v : ZVec d) (hv : infNorm v ≤ 2^f) :
      (rawVecEnc (List.ofFn v)).length ≤ d*(2*(f+2)+1) := by
    have hh := length_encList_le encIntBin (List.ofFn v) (b:=f+2) (by
      intro z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact RuntimeWalkSpec.int_bits ((coord_le_inf v i).trans hv))
    simpa only [List.length_ofFn] using hh
  have h₁ := hlist r hr
  have h₂ := hlist a ha
  change (encProd rawVecEnc rawVecEnc (List.ofFn r,List.ofFn a)).length ≤ _
  rw [length_encProd]
  nlinarith only [h₁,h₂]

theorem rawIter_bits (x : RawInput) (k : ℕ) (hk : k ≤ x.2.length) :
    (rawStateEnc ((rawStep x.1)^[k] (rawInitial x))).length ≤ rawCap x := by
  rw [rawInitial_pack]
  by_cases hn : x.1 = 0
  · have hstep : rawStep x.1 = id := by funext s; simp [rawStep,hn]
    simp only [hstep,Function.iterate_id,id_eq]
    exact packed_bits (asVec x.2) 0 (inputNorm_bound x) (by simp [infNorm])
  · have hN : 0 < x.1 := Nat.pos_of_ne_zero hn
    rw [rawIter_pack hN]
    have hr := (typedIter_res_bound hN (asVec x.2) 0 k).trans (inputNorm_bound x)
    refine packed_bits _ _ hr ?_
    rw [typedIter_acc]
    simp only [Pi.zero_apply,mul_zero,zero_add]
    have h := compress_inf_bound (find x.1) (fun r hr => find_good hN hr) hN k (asVec x.2)
    have hle : infNorm (compress x.1 (B x.2.length x.1) (find x.1) k (asVec x.2)) ≤
        x.1 * infNorm (compress x.1 (B x.2.length x.1) (find x.1) k (asVec x.2)) := by
      simpa using Nat.mul_le_mul_right _ hN
    exact hle.trans (h.le.trans (base_pow_bound x hk))

theorem rawInitial_time : ComputableInPolyTime rawInitial rawInputEnc rawStateEnc :=
  (snd _ _).prod (zeroList_time.comp (snd _ _))

theorem rawLoop_time : ComputableInPolyTime rawLoop rawInputEnc rawStateEnc :=
  iterateWith (step := rawStep) (fst _ _) ((length_list encIntBin).comp (snd _ _))
    rawInitial_time rawStep_time rawCap_poly rawIter_bits

theorem rawCompress_time : ComputableInPolyTime rawCompress rawInputEnc rawVecEnc :=
  (unary_le' (fst _ _) (const 1)).ite_decide (zeroList_time.comp (snd _ _)) rawLoop_time.snd'

#print axioms rawLoop_time
#print axioms rawCompress_time
#print axioms rawStep_pack
#print axioms rawStep_time
#print axioms rawCompress_eq
end PCTSP.FrankTardos
