module

public import PCTSP.RuntimeRationalFeasGrowthV12
public import PCTSP.RationalEllipsoidDirectionV12

@[expose] public section

/-! Exact quotient identities: the integer representation implements the
rational ellipsoid center and shape updates, without rounding the matrix. -/
namespace PCTSP.RuntimeRationalFeasV12
open RationalEllipsoid (Vec Mat H Q eps)
open Matrix
open scoped BigOperators
set_option maxHeartbeats 1500000

def decodeVec (m : ℕ) (v : RawVec) : Vec m := fun i => (v.getD i 0 : ℚ)
def decodePoint (m : ℕ) (p : Point) : Vec m := fun i => (p.2.getD i 0 : ℚ)/p.1
def decodeMat (m : ℕ) (s : State) : Mat m := fun i j => (ent s.2 i j : ℚ)/s.1.1
def decodeU (m : ℕ) (h : RawVec) (s : State) : Vec m :=
  fun i => ((rawU m (transMulVec m s.2 h)).getD i 0 : ℚ)/Q m

theorem mulVec_cast (m : ℕ) (P : RawMat) (u : RawVec) (i : Fin m) :
    ((mulVec m P u).getD i 0 : ℚ) = ∑ j : Fin m, (ent P i j : ℚ)*(u.getD j 0 : ℚ) := by
  rw [mulVec,tab_get _ _ _ i.isLt,dotRaw_eq,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Int.cast_mul]
  rfl

theorem decode_mulVec (m : ℕ) (h : RawVec) (s : State) (i : Fin m) :
    (decodeMat m s *ᵥ decodeU m h s) i =
      ((mulVec m s.2 (rawU m (transMulVec m s.2 h))).getD i 0 : ℚ) / (s.1.1*Q m:ℕ) := by
  rw [Matrix.mulVec_apply,dotProduct,mulVec_cast,Nat.cast_mul]
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Matrix.row,decodeMat,decodeU]
  ring

theorem decodeInitial_center (m : ℕ) : decodePoint m (rawInitial m).1 = 0 := by
  ext i
  simp only [decodePoint,rawInitial,tab_get _ _ _ i.isLt,Int.cast_zero,zero_div,Pi.zero_apply]

theorem decodeInitial_shape (m : ℕ) : decodeMat m (rawInitial m) = (2*(m:ℚ)) • (1 : Mat m) := by
  ext i j
  simp only [decodeMat,rawInitial,matTab_ent _ _ _ _ i.isLt j.isLt,Nat.cast_one,div_one,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases hij : i = j
  · subst j
    simp
  · have hh : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij,hh]

theorem decodeStep_center {m : ℕ} (hm : 0 < m) (h : RawVec) (s : State)
    (hS : 0 < s.1.1) :
    decodePoint m (rawStep m h s).1 =
      RationalEllipsoid.center (eps m) (decodeU m h s) (decodePoint m s.1) (decodeMat m s) := by
  have hH := (RationalEllipsoid.H_pos hm).ne'
  have hQ := (RationalEllipsoid.Q_pos hm).ne'
  have hS' : (s.1.1 : ℚ) ≠ 0 := by exact_mod_cast hS.ne'
  ext i
  simp only [decodePoint,rawStep,tab_get _ _ _ i.isLt,RationalEllipsoid.center,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,decode_mulVec,RationalEllipsoid.eps_eq_inv_H]
  push_cast
  unfold F
  push_cast
  field_simp

theorem decodeStep_shape {m : ℕ} (hm : 0 < m) (h : RawVec) (s : State)
    (hS : 0 < s.1.1) :
    decodeMat m (rawStep m h s) =
      RationalEllipsoid.shape (eps m) (decodeU m h s) (decodeMat m s) := by
  have hH := (RationalEllipsoid.H_pos hm).ne'
  have hQ := (RationalEllipsoid.Q_pos hm).ne'
  have hS' : (s.1.1 : ℚ) ≠ 0 := by exact_mod_cast hS.ne'
  unfold RationalEllipsoid.shape RationalEllipsoid.rankOne
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_vecMulVec]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,smul_eq_mul,
    decode_mulVec,RationalEllipsoid.eps_eq_inv_H]
  simp only [decodeMat,decodeU,rawStep,matTab_ent _ _ _ _ i.isLt j.isLt]
  push_cast
  unfold F
  push_cast
  field_simp

#print axioms decodeStep_center
#print axioms decodeStep_shape

end PCTSP.RuntimeRationalFeasV12
