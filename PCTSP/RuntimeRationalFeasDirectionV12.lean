module

public import Mathlib.Data.List.GetD
public import PCTSP.RationalEllipsoidInitialV12
public import PCTSP.RuntimeRationalFeasGrowthV12

@[expose] public section

namespace PCTSP.RuntimeRationalFeasV12
open Matrix
open RationalEllipsoid (H Q)
open scoped BigOperators

/-- The clamped integer truncation in the machine program agrees with rational truncation. -/
theorem trunc_eq_rational (m B : ℕ) (z : ℤ) (hB : 0 < B) (hz : z.natAbs ≤ B) :
    trunc m B z = RationalEllipsoid.trunc ((H m:ℚ)*(z:ℚ)/(B:ℚ)) := by
  have hB' : (0:ℚ)<B := by positivity
  have hh : H m*z.natAbs/B ≤ H m := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm B]
    exact Nat.mul_le_mul_left _ hz
  unfold trunc truncMag RationalEllipsoid.trunc
  rw [min_eq_right hh]
  split_ifs with h h' h'
  · have he : (0:ℚ) ≤ H m := Nat.cast_nonneg _
    have hz' : (z:ℚ) < 0 := by exact_mod_cast h
    have hh' : (H m:ℚ)*(z:ℚ)/(B:ℚ) = 0 :=
      le_antisymm (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos he hz'.le) hB'.le) h'
    have hH : (H m:ℚ)=0 := by
      have := (div_eq_zero_iff).mp hh'
      rcases this with hn|hn
      · exact (mul_eq_zero.mp hn).resolve_right hz'.ne
      · exact (hB'.ne' hn).elim
    have hH' : H m = 0 := by exact_mod_cast hH
    simp [hH']
  · have hn : (↑z.natAbs:ℚ) = -(z:ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
    rw [show -((H m:ℚ)*(z:ℚ)/(B:ℚ)) = ((H m*z.natAbs:ℕ):ℚ)/(B:ℚ) by push_cast; rw [hn]; ring,
      Rat.floor_natCast_div_natCast]
    rw [Int.natCast_ediv]
  · have hn : (↑z.natAbs:ℚ) = (z:ℚ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_not_gt h)]
    rw [show (H m:ℚ)*(z:ℚ)/(B:ℚ) = ((H m*z.natAbs:ℕ):ℚ)/(B:ℚ) by push_cast; rw [hn],
      Rat.floor_natCast_div_natCast]
    exact Int.natCast_ediv ..
  · exfalso
    apply h'
    have hz' : (0:ℚ) ≤ z := by exact_mod_cast (le_of_not_gt h)
    positivity

/-- The integer infinity norm used by Frank-Tardos is the rational max absolute coordinate. -/
theorem normalMax_intVec {m : ℕ} (hm : 0<m) (z : Fin m → ℤ) :
    RationalEllipsoid.normalMax (fun i => (z i : ℚ)) = (FrankTardos.infNorm z : ℚ) := by
  have hcast : ∀ i, |(z i:ℚ)| = (z i).natAbs := by
    intro i
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  obtain ⟨hl,i,hi⟩ := RationalEllipsoid.normalMax_spec hm (fun i => (z i : ℚ))
  apply le_antisymm
  · rw [← hi,hcast]
    exact_mod_cast FrankTardos.coord_le_inf z i
  · rw [← hi,hcast]
    apply Nat.cast_le.mpr
    apply FrankTardos.infNorm_le
    intro j
    have hh := hl j
    rw [← hi,hcast,hcast] at hh
    exact_mod_cast hh

theorem list_eq_ofFn_getD {m : ℕ} (l : RawVec) (hl : l.length=m) :
    l = List.ofFn (fun i : Fin m => l.getD i 0) := by
  apply List.ext_getElem (by simp [hl])
  intro i hi hj
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hi]

/-- The rounded direction computed by `rawU` is the specified rational weight. -/
theorem rawU_weight {m : ℕ} (hm : 0<m) (b : RawVec) (hbl : b.length = m)
    (hb : (fun i : Fin m => (b.getD i 0 : ℚ)) ≠ 0) :
    (fun i : Fin m => ((rawU m b).getD i 0 : ℚ)/(Q m:ℚ)) =
      RationalEllipsoid.weight (fun i : Fin m => (b.getD i 0 : ℚ)) := by
  let z : Fin m → ℤ := fun i => b.getD i 0
  let zq : RationalEllipsoid.Vec m := fun i => (z i : ℚ)
  have hz : z ≠ 0 := by
    intro he
    apply hb
    change zq = 0
    ext i
    simp [zq,he]
  have hnorm : FrankTardos.rawNorm b = FrankTardos.infNorm z := by
    rw [list_eq_ofFn_getD b hbl,FrankTardos.rawNorm_ofFn]
  have hnormq : RationalEllipsoid.normalMax zq = (FrankTardos.rawNorm b : ℚ) := by
    rw [hnorm]
    exact normalMax_intVec hm z
  have hB : 0<FrankTardos.rawNorm b := by rw [hnorm]; exact FrankTardos.infNorm_pos hz
  ext i
  rw [rawU,tab_get _ _ _ i.isLt]
  change ((trunc m (FrankTardos.rawNorm b) (z i):ℤ):ℚ)/(Q m:ℚ) = RationalEllipsoid.weight zq i
  unfold RationalEllipsoid.weight
  rw [hnormq, trunc_eq_rational m _ _ hB (by rw [hnorm]; exact FrankTardos.coord_le_inf z i)]

/-- The integer matrix and normal are decoded without any assumptions on list shape. -/
theorem decode_transMulVec {m : ℕ} (P : RawMat) (h : RawVec) :
    (fun i : Fin m => ((transMulVec m P h).getD i 0 : ℚ)) =
      Matrix.transpose ((fun i j : Fin m => (ent P i j : ℚ)) : RationalEllipsoid.Mat m) *ᵥ
        (fun i : Fin m => (h.getD i 0 : ℚ)) := by
  ext i
  rw [transMulVec,tab_get _ _ _ i.isLt,dotRaw_eq,Matrix.mulVec_apply, dotProduct]
  simp only [Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [tab_get _ _ _ j.isLt]
  rfl

/-- The integer direction divided by Q coincides with the manuscript's direction
computed from the rational decoded state. -/
theorem rawU_decoded_weight {m : ℕ} (hm : 0<m) (P : RawMat) (h : RawVec) (S : ℕ) (hS : 0<S)
    (hb : Matrix.transpose ((fun i j : Fin m => (ent P i j:ℚ)/(S:ℚ)) : RationalEllipsoid.Mat m) *ᵥ
      (fun i : Fin m => (h.getD i 0 : ℚ)) ≠ 0) :
    (fun i : Fin m => ((rawU m (transMulVec m P h)).getD i 0 : ℚ)/(Q m:ℚ)) =
      RationalEllipsoid.weight (Matrix.transpose ((fun i j : Fin m => (ent P i j:ℚ)/(S:ℚ)) : RationalEllipsoid.Mat m) *ᵥ
        (fun i : Fin m => (h.getD i 0 : ℚ))) := by
  let A : RationalEllipsoid.Mat m := fun i j => (ent P i j:ℚ)/(S:ℚ)
  let hn : RationalEllipsoid.Vec m := fun i => h.getD i 0
  have hS' : (0:ℚ)<S := by positivity
  have heq : (fun i : Fin m => ((transMulVec m P h).getD i 0:ℚ)) = (S:ℚ) • (A.transpose *ᵥ hn) := by
    rw [decode_transMulVec, ← Matrix.smul_mulVec]
    congr 1
    ext i j
    change (ent P j i : ℚ) = (S:ℚ)*((ent P j i:ℚ)/(S:ℚ))
    field_simp
  have hbn : (fun i : Fin m => ((transMulVec m P h).getD i 0:ℚ)) ≠ 0 := by
    rw [heq]
    exact smul_ne_zero hS'.ne' hb
  rw [rawU_weight hm _ (by simp [transMulVec]) hbn, heq]
  exact RationalEllipsoid.weight_pos_smul hm _ hS' _ hb

end PCTSP.RuntimeRationalFeasV12
