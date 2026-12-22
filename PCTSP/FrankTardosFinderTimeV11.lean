module

public import CslibFrontier.Computability.PolyTime.Int.ExactDiv
public import CslibFrontier.Computability.PolyTime.Int.Table
public import Mathlib.Data.List.GetD
public import PCTSP.FrankTardosLLLV11
public import PCTSP.FrankTardosInterfaceV11
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Foundations.Data.List.FoldMax
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

@[expose] public section

/-! A raw list implementation of the simultaneous approximation step, using
the same LLL machine certified in CSLib. All list lengths are unary; signed
coordinates and lattice scales are binary. -/
namespace PCTSP.FrankTardos
open Finset Cslib Cslib.LinearAlgebra Cslib.Algorithms.LatticeReduction
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.IntTable
set_option maxHeartbeats 1500000

abbrev RawVec := List ℤ
abbrev rawVecEnc := encList encIntBin
abbrev RawInput := ℕ × RawVec
abbrev rawInputEnc := encProd encUnary rawVecEnc

def rawNorm (rs : RawVec) : ℕ := (rs.map Int.natAbs).foldl max 0

theorem rawNorm_eq (rs : RawVec) : rawNorm rs = infNorm (asVec rs) := by
  apply le_antisymm
  · apply List.foldl_max_le (Nat.zero_le _)
    intro v hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hz
    have hh := coord_le_inf (asVec rs) ⟨i,hi⟩
    unfold asVec at hh
    rw [List.getD_eq_getElem _ _ hi,he] at hh
    exact hh
  · apply infNorm_le
    intro i
    unfold asVec
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact List.mem_le_foldl_max (List.mem_map_of_mem (f := Int.natAbs) (List.getElem_mem _))

private theorem maxList_time : ComputableInPolyTime (fun xs : List ℕ => xs.foldl max 0)
    (encList encNat) encNat := by
  have hmax : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => max p.1.2 p.2)
      (encProd (encProd (encList encNat) encNat) encNat) encNat :=
    binary_max' (fst _ _).snd' (snd _ _)
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encNat)
    (encL := encList encNat) (growth := fun xs => (encList encNat xs).length)
    (const 0) ⟨id', hmax, inferInstance, inferInstance⟩ ⟨PolyBounded.self, ?_⟩
  intro xs state value hv
  have hb := length_le_encList_of_mem encNat hv
  rcases le_total state value with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> omega

@[local fun_prop] theorem rawNorm_time : ComputableInPolyTime rawNorm rawVecEnc encNat :=
  maxList_time.comp (.map intBin_natAbs)

@[local fun_prop] theorem H_time : ComputableInPolyTime (fun x : RawInput => H x.2.length x.1) rawInputEnc encNat := by
  exact binary_mul' (binary_mul' (const 4) (unary_to_binary.comp (fst _ _)))
    (binary_pow' (const 2) ((length_list encIntBin).comp (snd _ _)))

@[local fun_prop] theorem K_time : ComputableInPolyTime (fun x : RawInput => K x.2.length x.1) rawInputEnc encNat :=
  binary_pow' H_time ((length_list encIntBin).comp (snd _ _))

@[local fun_prop] theorem D_time : ComputableInPolyTime (fun x : RawInput => D x.2.length x.1) rawInputEnc encNat :=
  binary_mul' H_time K_time

@[local fun_prop] theorem B_time : ComputableInPolyTime (fun x : RawInput => B x.2.length x.1) rawInputEnc encNat :=
  binary_mul' (binary_mul' (const 2) (binary_pow' (const 2) ((length_list encIntBin).comp (snd _ _)))) K_time

@[local fun_prop] theorem base_time : ComputableInPolyTime (fun x : RawInput => base x.1 (B x.2.length x.1)) rawInputEnc encNat :=
  binary_add' (binary_mul' (unary_to_binary.comp (fst _ _)) B_time) (const 1)

def rawRound (x : RawInput) (j : ℕ) : ℤ :=
  (D x.2.length x.1:ℤ)*x.2.getD j 0/(rawNorm x.2:ℤ)

@[local fun_prop] theorem rawRound_time : ComputableInPolyTime (fun z : RawInput × ℕ => rawRound z.1 z.2)
    (encProd rawInputEnc encUnary) encIntBin := by
  exact intBin_ediv' (intBin_mul' (intBin_natCast.comp (D_time.comp (fst _ _)))
    (listGetDWithInput (fst _ _).snd' (snd _ _) 0))
    (intBin_natCast.comp (rawNorm_time.comp (fst _ _).snd'))

def rawBasisEntry (x : RawInput) (i j : ℕ) : ℤ :=
  if i = 0 then if j = 0 then 1 else rawRound x (j-1)
  else if j = 0 then 0 else if i = j then (D x.2.length x.1:ℤ) else 0

def rawBasis (x : RawInput) : IntTable :=
  RowTable.tabulate (x.2.length+1) (x.2.length+1) (rawBasisEntry x)

@[local fun_prop] theorem rawBasis_time : ComputableInPolyTime rawBasis rawInputEnc IntTable.enc := by
  unfold rawBasis RowTable.tabulate
  change ComputableInPolyTime (fun x : RawInput => (⟨x.2.length+1,x.2.length+1, tabulateTable (x.2.length+1) (x.2.length+1) (rawBasisEntry x)⟩ : IntTable)) _ _
  have dim := unary_succ.comp ((length_list encIntBin).comp (snd encUnary rawVecEnc))
  refine IntTable.enc_mk_polyTime dim dim (computableInPolyTime_tabulateTable dim dim ?_)
  have ctx : ComputableInPolyTime (fun p : TableIndex RawInput => p.ctx) (encTableIndex rawInputEnc) rawInputEnc := by polytime
  have i : ComputableInPolyTime (fun p : TableIndex RawInput => p.row) (encTableIndex rawInputEnc) encUnary := by polytime
  have j : ComputableInPolyTime (fun p : TableIndex RawInput => p.col) (encTableIndex rawInputEnc) encUnary := by polytime
  have iz := i.decide_eq' (const 0)
  have jz := j.decide_eq' (const 0)
  have ij := i.decide_eq' j
  have rr := rawRound_time.comp (ctx.prod (unary_sub' j (const 1)))
  exact iz.ite_decide (jz.ite_decide (const 1) rr)
    (jz.ite_decide (const 0) (ij.ite_decide (intBin_natCast.comp (D_time.comp ctx)) (const 0)))

theorem rawBasis_eq (x : RawInput) :
    rawBasis x = RowTable.ofMatrix (basis (D x.2.length x.1:ℤ) (rounded x.1 (asVec x.2))) := by
  refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _) (RowTable.wellFormed_ofMatrix _) rfl rfl ?_
  intro i hi j hj
  change i < x.2.length+1 at hi
  change j < x.2.length+1 at hj
  rw [rawBasis,RowTable.entry_tabulate_of_lt _ hi hj,RowTable.entry_ofMatrix_of_lt _ hi hj]
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [rawBasisEntry,ite_true,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
      have h : (⟨j+1,hj⟩ : Fin (x.2.length+1)) = (⟨j,by omega⟩ : Fin x.2.length).succ := rfl
      rw [h]
      change rawRound x j = rounded x.1 (asVec x.2) ⟨j,by omega⟩
      simp only [rawRound,rounded,rawNorm_eq,asVec]
  | succ i =>
    have h : (⟨i+1,hi⟩ : Fin (x.2.length+1)) = (⟨i,by omega⟩ : Fin x.2.length).succ := rfl
    rw [h]
    cases j with
    | zero => rfl
    | succ j =>
      have h : (⟨j+1,hj⟩ : Fin (x.2.length+1)) = (⟨j,by omega⟩ : Fin x.2.length).succ := rfl
      rw [h,basis_succ_succ]
      simp [rawBasisEntry,Fin.mk.injEq]

def rawFirst (x : RawInput) (j : ℕ) : ℤ := (lllIntTable (rawBasis x)).entry 0 j

@[local fun_prop] theorem rawFirst_time : ComputableInPolyTime (fun z : RawInput × ℕ => rawFirst z.1 z.2)
    (encProd rawInputEnc encUnary) encIntBin := by
  unfold rawFirst
  polytime

def rawOrient (x : RawInput) (j : ℕ) : ℤ := if rawFirst x 0 < 0 then -rawFirst x j else rawFirst x j

@[local fun_prop] theorem rawOrient_time : ComputableInPolyTime (fun z : RawInput × ℕ => rawOrient z.1 z.2)
    (encProd rawInputEnc encUnary) encIntBin := by
  let f := rawFirst_time
  exact (intBin_lt' (f.comp ((fst _ _).prod (const 0))) (const 0)).ite_decide (intBin_neg.comp f) f

def rawP (x : RawInput) (i : ℕ) : ℤ :=
  (rawOrient x 0 * rawRound x i - rawOrient x (i+1))/(D x.2.length x.1:ℤ)

@[local fun_prop] theorem rawP_time : ComputableInPolyTime (fun z : RawInput × ℕ => rawP z.1 z.2)
    (encProd rawInputEnc encUnary) encIntBin := by
  exact intBin_ediv' (intBin_sub' (intBin_mul' (rawOrient_time.comp ((fst _ _).prod (const 0))) rawRound_time)
    (rawOrient_time.comp ((fst _ _).prod (unary_succ.comp (snd _ _)))))
    (intBin_natCast.comp (D_time.comp (fst _ _)))

def rawFind (x : RawInput) : ℤ × RawVec :=
  (rawOrient x 0,(List.range x.2.length).map (rawP x))

@[local fun_prop] theorem rawFind_time : ComputableInPolyTime rawFind rawInputEnc (encProd encIntBin rawVecEnc) :=
  (rawOrient_time.comp (id'.prod (const 0))).prod
    (mapWithInput (range.comp ((length_list encIntBin).comp (snd _ _))) rawP_time)

theorem rawOrient_eq (x : RawInput) (i : Fin (x.2.length+1)) :
    rawOrient x i.val = orient (firstRow (D x.2.length x.1:ℤ) (rounded x.1 (asVec x.2))) i := by
  unfold rawOrient rawFirst orient firstRow
  rw [rawBasis_eq]
  by_cases h : RowTable.entry (lllIntTable (RowTable.ofMatrix (basis (D x.2.length x.1:ℤ) (rounded x.1 (asVec x.2))))) 0 0 < 0 <;> simp [h]

theorem rawP_eq (x : RawInput) (i : Fin x.2.length) :
    rawP x i.val = (find x.1 (asVec x.2)).2 i := by
  unfold rawP find decode
  rw [show rawOrient x 0 = orient (firstRow (D x.2.length x.1:ℤ) (rounded x.1 (asVec x.2))) 0 from rawOrient_eq x 0,
    show rawOrient x (i.val+1) = orient (firstRow (D x.2.length x.1:ℤ) (rounded x.1 (asVec x.2))) i.succ from rawOrient_eq x i.succ]
  simp [rawRound,rounded,rawNorm_eq,asVec]

theorem rawFind_eq (x : RawInput) :
    rawFind x = ((find x.1 (asVec x.2)).1,List.ofFn (find x.1 (asVec x.2)).2) := by
  apply Prod.ext
  · exact rawOrient_eq x 0
  · unfold rawFind
    change (List.range x.2.length).map (rawP x) = List.ofFn (find x.1 (asVec x.2)).2
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      exact rawP_eq x ⟨i,by simpa using hi⟩

#print axioms rawFind_time
#print axioms rawFind_eq
end PCTSP.FrankTardos
