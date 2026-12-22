module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeRationalFeasStepV12

@[expose] public section

namespace PCTSP.RuntimeRationalFeasV12
open Turing.MultiTapeTM ComputableInPolyTime
open RationalEllipsoid (H Q)
open scoped BigOperators
set_option maxHeartbeats 1500000

@[simp] theorem tab_length (m : ℕ) (g : ℕ → ℤ) : (tab m g).length = m := by simp [tab]
@[simp] theorem matTab_length (m : ℕ) (g : ℕ → ℕ → ℤ) : (matTab m g).length = m := by simp [matTab]
theorem tab_get (m i : ℕ) (g : ℕ → ℤ) (hi : i < m) :
    (tab m g).getD i 0 = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [tab]

theorem matTab_row (m i : ℕ) (g : ℕ → ℕ → ℤ) (hi : i < m) :
    (matTab m g).getD i [] = tab m (g i) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [matTab]
theorem matTab_ent (m i j : ℕ) (g : ℕ → ℕ → ℤ) (hi : i < m) (hj : j < m) :
    ent (matTab m g) i j = g i j := by rw [ent,matTab_row _ _ _ hi,tab_get _ _ _ hj]

theorem tab_bound {m R : ℕ} {g : ℕ → ℤ} (hg : ∀ i, i < m → (g i).natAbs ≤ R) :
    ∀ i, ((tab m g).getD i 0).natAbs ≤ R := by
  intro i
  by_cases hi : i < m
  · rw [tab_get _ _ _ hi]; exact hg _ hi
  · rw [List.getD_eq_default _ _ (by simpa using hi)]
    simp

theorem matTab_bound {m R : ℕ} {g : ℕ → ℕ → ℤ}
    (hg : ∀ i j, i < m → j < m → (g i j).natAbs ≤ R) :
    ∀ i j, (ent (matTab m g) i j).natAbs ≤ R := by
  intro i j
  by_cases hi : i < m
  · rw [ent,matTab_row _ _ _ hi]
    exact tab_bound (hg i · hi) j
  · rw [ent,List.getD_eq_default (matTab m g) [] (by simpa using hi)]
    simp

theorem trunc_bound (m B : ℕ) (z : ℤ) : (trunc m B z).natAbs ≤ H m := by
  unfold trunc
  split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast,truncMag] <;> exact min_le_left _ _

theorem rawU_bound (m : ℕ) (b : RawVec) (i : ℕ) : ((rawU m b).getD i 0).natAbs ≤ H m :=
  tab_bound (fun _ _ => trunc_bound _ _ _) i

theorem tab_eq_ofFn (m : ℕ) (g : ℕ → ℤ) : tab m g = List.ofFn (fun i : Fin m => g i) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [tab]

theorem dotRaw_eq (m : ℕ) (v w : RawVec) :
    dotRaw m v w = ∑ i : Fin m, v.getD i 0 * w.getD i 0 := by
  rw [dotRaw,tab_eq_ofFn,List.sum_ofFn]

theorem sum_natAbs_le {ι : Type} (s : Finset ι) (g : ι → ℤ) :
    (∑ i ∈ s, g i).natAbs ≤ ∑ i ∈ s, (g i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem dotRaw_bound (m R T : ℕ) (v w : RawVec)
    (hv : ∀ i, (v.getD i 0).natAbs ≤ R) (hw : ∀ i, (w.getD i 0).natAbs ≤ T) :
    (dotRaw m v w).natAbs ≤ m*R*T := by
  rw [dotRaw_eq]
  apply (sum_natAbs_le _ _).trans
  calc
    _ ≤ ∑ i : Fin m, R*T := Finset.sum_le_sum fun i _ => by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hv i) (hw i)
    _ = _ := by simp [mul_assoc]

theorem mulVec_bound (m R T : ℕ) (P : RawMat) (v : RawVec)
    (hP : ∀ i j, (ent P i j).natAbs ≤ R) (hv : ∀ i, (v.getD i 0).natAbs ≤ T) :
    ∀ i, ((mulVec m P v).getD i 0).natAbs ≤ m*R*T :=
  tab_bound fun i _ => dotRaw_bound m R T _ _ (hP i) hv

def Sized (m : ℕ) (s : State) : Prop :=
  s.1.2.length = m ∧ s.2.length = m ∧ ∀ r ∈ s.2, r.length = m
def WellFormed (m : ℕ) (s : State) : Prop := 0 < s.1.1 ∧ Sized m s
def Bounded (R : ℕ) (s : State) : Prop :=
  s.1.1 ≤ R ∧ (∀ i, (s.1.2.getD i 0).natAbs ≤ R) ∧ ∀ i j, (ent s.2 i j).natAbs ≤ R

theorem matTab_sized (m : ℕ) (g : ℕ → ℕ → ℤ) : ∀ r ∈ matTab m g, r.length = m := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  simp

theorem rawInitial_sized (m : ℕ) : Sized m (rawInitial m) :=
  ⟨tab_length _ _,matTab_length _ _,matTab_sized _ _⟩
theorem rawStep_sized (m : ℕ) (h : RawVec) (s : State) : Sized m (rawStep m h s) :=
  ⟨tab_length _ _,matTab_length _ _,matTab_sized _ _⟩
theorem rawInitial_wf (m : ℕ) : WellFormed m (rawInitial m) :=
  ⟨by simp [rawInitial],rawInitial_sized _⟩
theorem F_pos {m : ℕ} (hm : 0 < m) : 0 < F m := by simp only [F,Q,H]; positivity
theorem rawStep_wf {m : ℕ} (hm : 0 < m) (h : RawVec) {s : State} (hs : WellFormed m s) :
    WellFormed m (rawStep m h s) :=
  ⟨Nat.mul_pos (F_pos hm) hs.1,rawStep_sized _ _ _⟩
theorem rawInitial_bound (m : ℕ) : Bounded (2*m+1) (rawInitial m) := by
  refine ⟨by simp [rawInitial],tab_bound (fun _ _ => by simp),matTab_bound ?_⟩
  intro i j hi hj
  split <;> simp only [Int.natAbs_natCast,Int.natAbs_zero] <;> omega

-- Every numerator and the denominator gain at most log K bits in a step.
-- This bound uses only the truncation bound, independently of the size and
-- validity of the separating normal.
def K (m : ℕ) : ℕ :=
  1 + F m + 4*H m^2*Q m*m*H m + (H m^2+16)*(H m*Q m^2+m*H m^2)
theorem K_pos (m : ℕ) : 0 < K m := by unfold K; omega

theorem rawStep_bound {m R : ℕ} (s : State) (h : RawVec) (hs : Bounded R s) :
    Bounded (K m * R) (rawStep m h s) := by
  let u := rawU m (transMulVec m s.2 h)
  let Pu := mulVec m s.2 u
  have hp := mulVec_bound m R (H m) s.2 u hs.2.2 (rawU_bound _ _)
  have hc : F m + 4*H m^2*Q m*m*H m ≤ K m := by unfold K; omega
  have ha : (H m^2+16)*(H m*Q m^2+m*H m^2) ≤ K m := by unfold K; omega
  refine ⟨Nat.mul_le_mul (by unfold K; omega) hs.1,tab_bound ?_,matTab_bound ?_⟩
  · intro i hi
    change ((F m:ℤ)*s.1.2.getD i 0 - (4*H m^2*Q m:ℕ)*Pu.getD i 0).natAbs ≤ _
    apply (Int.natAbs_sub_le _ _).trans
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    calc
      _ ≤ F m*R + 4*H m^2*Q m*(m*R*H m) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (hs.2.1 i)) (Nat.mul_le_mul_left _ (hp i))
      _ = (F m + 4*H m^2*Q m*m*H m)*R := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  · intro i j hi hj
    change ((H m^2+16:ℕ)*((H m*Q m^2:ℕ)*ent s.2 i j - Pu.getD i 0*u.getD j 0)).natAbs ≤ _
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    apply (Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _)).trans
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    calc
      _ ≤ (H m^2+16)*(H m*Q m^2*R + (m*R*H m)*H m) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (hs.2.2 i j))
          (Nat.mul_le_mul (hp i) (rawU_bound _ _ _)))
      _ = ((H m^2+16)*(H m*Q m^2+m*H m^2))*R := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ha

theorem K_time : ComputableInPolyTime K encUnary encNat :=
  binary_add' (binary_add' (binary_add' (const 1) F_time)
    (binary_mul' (binary_mul' centerCoef_time unary_to_binary) H_time))
    (binary_mul' shapeCoef_time
      (binary_add' shapeDiag_time (binary_mul' unary_to_binary (binary_pow' H_time (const 2)))))

def width (m k : ℕ) : ℕ :=
  (encNat (2*m+1)).length + k*(encNat (K m)).length

theorem width_bound (m k : ℕ) : (2*m+1)*K m^k ≤ 2^width m k := by
  calc
    _ ≤ 2^(encNat (2*m+1)).length * (2^(encNat (K m)).length)^k :=
      Nat.mul_le_mul (FrankTardos.nat_bit_bound _) (Nat.pow_le_pow_left (FrankTardos.nat_bit_bound _) _)
    _ = _ := by rw [←pow_mul,←pow_add]; congr 1; unfold width; ring

def vecBits (m w : ℕ) : ℕ := m*(2*(w+2)+1)
def matBits (m w : ℕ) : ℕ := m*(2*vecBits m w+1)
def stateBits (m w : ℕ) : ℕ := 2*(2*(w+1)+1+vecBits m w)+1+matBits m w

theorem vec_bits {v : RawVec} {m w : ℕ} (hm : v.length = m)
    (hv : ∀ i, (v.getD i 0).natAbs ≤ 2^w) :
    (vecEnc v).length ≤ vecBits m w := by
  have h := length_encList_le encIntBin v (b := w+2) (by
    intro z hz
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hz
    have hh := hv i
    rw [List.getD_eq_getElem _ _ hi,he] at hh
    exact RuntimeWalkSpec.int_bits hh)
  rwa [hm] at h

theorem state_bits {m w : ℕ} {s : State} (hs : Sized m s) (h : Bounded (2^w) s) :
    (stateEnc s).length ≤ stateBits m w := by
  have hb : (encNat s.1.1).length ≤ w+1 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size h.1).trans_eq Nat.size_pow
  have hc := vec_bits hs.1 h.2.1
  have hp := length_encList_le vecEnc s.2 (b := vecBits m w) (by
    intro r hr
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hr
    apply vec_bits (hs.2.2 r hr)
    intro j
    have hh := h.2.2 i j
    unfold ent at hh
    rwa [List.getD_eq_getElem _ _ hi,he] at hh)
  rw [hs.2.1] at hp
  change (matEnc s.2).length ≤ matBits m w at hp
  simp only [stateEnc,pointEnc,length_encProd,stateBits]
  omega

end PCTSP.RuntimeRationalFeasV12
