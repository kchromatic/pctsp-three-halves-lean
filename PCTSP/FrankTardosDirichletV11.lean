module

public import PCTSP.FrankTardosCoreV11
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

/-! Simultaneous integer approximation via a finite grid. This is an existence
argument for a short lattice vector; the executable approximation is LLL. -/
namespace PCTSP.FrankTardos
open Finset
set_option maxHeartbeats 1500000

def H (d N : ℕ) := 4*N*2^d
def K (d N : ℕ) := H d N ^ d
def D (d N : ℕ) := H d N * K d N
def B (d N : ℕ) := 2*2^d*K d N

theorem H_pos (d : ℕ) {N : ℕ} (hN : 0 < N) : 0 < H d N := by unfold H; positivity
theorem K_pos (d : ℕ) {N : ℕ} (hN : 0 < N) : 0 < K d N := by unfold K; exact pow_pos (H_pos d hN) _
theorem D_pos (d : ℕ) {N : ℕ} (hN : 0 < N) : 0 < D d N := Nat.mul_pos (H_pos d hN) (K_pos d hN)

theorem nat_div_eq_natAbs_sub_lt {a b k : ℕ} (hk : 0 < k) (h : a/k = b/k) :
    ((a:ℤ)-(b:ℤ)).natAbs < k := by
  have ha := Nat.mod_add_div a k
  have hb := Nat.mod_add_div b k
  rw [← h] at hb
  have he : (a:ℤ)-(b:ℤ) = ((a%k:ℕ):ℤ)-((b%k:ℕ):ℤ) := by omega
  rw [he]
  have := Nat.mod_lt a hk
  have := Nat.mod_lt b hk
  omega

theorem grid_short {d N : ℕ} (hN : 0 < N) (t : ZVec d) :
    ∃ (q : ℤ) (p : ZVec d), q ≠ 0 ∧ q.natAbs ≤ K d N ∧
      ∀ i, (q*t i - (D d N:ℤ)*p i).natAbs < K d N := by
  let M := K d N
  let L := D d N
  have hM : 0 < M := K_pos d hN
  have hL : 0 < (L:ℤ) := by exact_mod_cast D_pos d hN
  let r (a : Fin (M+1)) (i : Fin d) : ℕ := (((a.val:ℤ)*t i)%(L:ℤ)).toNat
  have hnon (a : Fin (M+1)) (i : Fin d) : 0 ≤ ((a.val:ℤ)*t i)%(L:ℤ) := Int.emod_nonneg _ (ne_of_gt hL)
  have hr (a : Fin (M+1)) (i : Fin d) : r a i < L :=
    (Int.toNat_lt (hnon a i)).2 (Int.emod_lt_of_pos _ hL)
  let bucket (a : Fin (M+1)) (i : Fin d) : Fin (H d N) :=
    ⟨r a i / M,(Nat.div_lt_iff_lt_mul hM).2 (hr a i)⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by simp [Fintype.card_pi,M,K])
  let q : ℤ := (a.val:ℤ)-(b.val:ℤ)
  let p : ZVec d := fun i => ((a.val:ℤ)*t i)/(L:ℤ)-((b.val:ℤ)*t i)/(L:ℤ)
  have hq : q ≠ 0 := by
    intro h
    apply hab
    apply Fin.ext
    dsimp [q] at h
    omega
  refine ⟨q,p,hq,by dsimp [q]; omega,?_⟩
  intro i
  have hd : r a i / M = r b i / M := congrArg Fin.val (congrFun he i)
  have hdist := nat_div_eq_natAbs_sub_lt hM hd
  have ha := Int.ediv_mul_add_emod ((a.val:ℤ)*t i) (L:ℤ)
  have hb := Int.ediv_mul_add_emod ((b.val:ℤ)*t i) (L:ℤ)
  have h := Int.toNat_of_nonneg (hnon a i)
  have h' := Int.toNat_of_nonneg (hnon b i)
  change ((r a i : ℕ):ℤ) = _ at h
  change ((r b i : ℕ):ℤ) = _ at h'
  have heq : q*t i - (L:ℤ)*p i = (r a i:ℤ)-(r b i:ℤ) := by
    dsimp [q,p]
    linarith only [ha,hb,h,h',show ((a.val:ℤ)-(b.val:ℤ))*t i = (a.val:ℤ)*t i - (b.val:ℤ)*t i by ring,
      show (L:ℤ)*((a.val:ℤ)*t i/(L:ℤ) - (b.val:ℤ)*t i/(L:ℤ)) = ((a.val:ℤ)*t i/(L:ℤ))*(L:ℤ)-((b.val:ℤ)*t i/(L:ℤ))*(L:ℤ) by ring]
  change (q*t i-(L:ℤ)*p i).natAbs < M
  rw [heq]
  exact hdist

#print axioms grid_short
end PCTSP.FrankTardos
