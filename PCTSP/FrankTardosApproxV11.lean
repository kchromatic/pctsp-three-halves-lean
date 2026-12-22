module

public import PCTSP.FrankTardosDirichletV11

@[expose] public section

/-! From a sufficiently short vector in the rounded integer lattice to
a rank-decreasing Frank--Tardos step. Only bounded-size lattice entries are
used even when the incoming residual has enormous magnitude. -/
namespace PCTSP.FrankTardos
open Finset
set_option maxHeartbeats 1500000

def rounded {d : ℕ} (N : ℕ) (r : ZVec d) : ZVec d := fun i => (D d N:ℤ)*r i/(infNorm r:ℤ)

def Q (d N : ℕ) := 2^d*K d N

theorem Q_pos (d : ℕ) {N : ℕ} (hN : 0 < N) : 0 < Q d N := by unfold Q; exact Nat.mul_pos (by positivity) (K_pos d hN)
theorem D_eq (d N : ℕ) : D d N = 4*N*Q d N := by unfold D H Q; ring
theorem B_eq (d N : ℕ) : B d N = 2*Q d N := by unfold B Q; ring

theorem rounded_bound {d N : ℕ} {r : ZVec d} (hr : r ≠ 0) : ∀ i, (rounded N r i).natAbs ≤ D d N := by
  have hR : 0 < (infNorm r : ℤ) := by exact_mod_cast infNorm_pos hr
  intro i
  have hc := coord_le_inf r i
  have hD : 0 ≤ (D d N:ℤ) := by positivity
  have hrup : r i ≤ (infNorm r:ℤ) := by omega
  have hrdown : -(infNorm r:ℤ) ≤ r i := by omega
  have hu := mul_le_mul_of_nonneg_left hrup hD
  have hl := mul_le_mul_of_nonneg_left hrdown hD
  have h1 := Int.ediv_le_of_le_mul hR hu
  have h2 : -(D d N:ℤ) ≤ rounded N r i := by
    have hl' : -(D d N:ℤ)*(infNorm r:ℤ) ≤ (D d N:ℤ)*r i := by linarith
    exact Int.le_ediv_of_mul_le hR hl'
  unfold rounded at h2
  unfold rounded
  omega

theorem step_error {d N : ℕ} (hN : 0 < N) {r p : ZVec d} (hr : r ≠ 0)
    {q : ℤ} (hq : q.natAbs ≤ Q d N)
    (he : ∀ i, (q * rounded N r i - (D d N:ℤ)*p i).natAbs ≤ Q d N) :
    ∀ i, 2*N*(residual q r p i).natAbs ≤ infNorm r := by
  let R := infNorm r
  let L := D d N
  have hR : 0 < (R:ℤ) := by exact_mod_cast infNorm_pos hr
  have hL : 0 < L := D_pos d hN
  intro i
  let s := ((L:ℤ)*r i) % (R:ℤ)
  have hs : s.natAbs ≤ R := by
    have h0 := Int.emod_nonneg ((L:ℤ)*r i) (ne_of_gt hR)
    have h1 := Int.emod_lt_of_pos ((L:ℤ)*r i) hR
    dsimp [s]; omega
  have hh : (L:ℤ)*residual q r p i = q*s+(R:ℤ)*(q*rounded N r i-(L:ℤ)*p i) := by
    have hf := Int.ediv_mul_add_emod ((L:ℤ)*r i) (R:ℤ)
    change rounded N r i*(R:ℤ)+s = (L:ℤ)*r i at hf
    unfold residual
    change (L:ℤ)*(q*r i-(R:ℤ)*p i) = _
    linear_combination -q*hf
  have hab := congrArg Int.natAbs hh
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hab
  have hsum := Int.natAbs_add_le (q*s) ((R:ℤ)*(q*rounded N r i-(L:ℤ)*p i))
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,← hab] at hsum
  have hprod1 := Nat.mul_le_mul hq hs
  have hprod2 := Nat.mul_le_mul_left R (he i)
  have hbound : L*(residual q r p i).natAbs ≤ 2*Q d N*R := by
    change q.natAbs * s.natAbs + R * (q * rounded N r i - (D d N : ℤ)*p i).natAbs ≥ L*(residual q r p i).natAbs at hsum
    nlinarith only [hsum,hprod1,hprod2]
  have hD : L = 4*N*Q d N := D_eq d N
  have hQ : 0 < Q d N := Q_pos d hN
  by_contra! hbad
  change R < 2*N*(residual q r p i).natAbs at hbad
  have hcontr := Nat.mul_lt_mul_of_pos_left hbad (show 0 < 2*Q d N by positivity)
  have hfin : L*(residual q r p i).natAbs ≤ 2*Q d N*R := hbound
  rw [hD] at hfin
  nlinarith only [hcontr,hfin]

theorem residual_lt {d N : ℕ} (hN : 0 < N) {r p : ZVec d} (hr : r ≠ 0)
    {q : ℤ} (he : ∀ i, 2*N*(residual q r p i).natAbs ≤ infNorm r) (i : Fin d) :
    (residual q r p i).natAbs < infNorm r := by
  have hR := infNorm_pos hr
  by_contra! hn
  have hh := he i
  nlinarith only [Nat.mul_le_mul_left (2*N) hn,hR,hN,hh,Nat.mul_le_mul_left (infNorm r) (show 2 ≤ 2*N by omega)]

theorem residual_zero_of_dvd {d N : ℕ} (hN : 0 < N) {r p : ZVec d} (hr : r ≠ 0)
    {q : ℤ} (he : ∀ i, 2*N*(residual q r p i).natAbs ≤ infNorm r)
    (i : Fin d) (hi : (infNorm r:ℤ) ∣ r i) : residual q r p i = 0 := by
  obtain ⟨c,hc⟩ := hi
  have hh : residual q r p i = (infNorm r:ℤ)*(q*c-p i) := by unfold residual; rw [hc]; ring
  have hsmall := residual_lt hN hr he i
  rw [hh,Int.natAbs_mul,Int.natAbs_natCast] at hsmall
  have hz : (q*c-p i).natAbs = 0 := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left (infNorm r) (show 1 ≤ (q*c-p i).natAbs by omega)
    omega
  rw [hh,show q*c-p i = 0 by omega,mul_zero]

theorem step_good {d N : ℕ} (hN : 0 < N) {r p : ZVec d} (hr : r ≠ 0)
    {q : ℤ} (hq0 : 0 < q) (hq : q.natAbs ≤ Q d N)
    (he : ∀ i, (q * rounded N r i - (D d N:ℤ)*p i).natAbs ≤ Q d N) :
    StepGood N (B d N) r (q,p) := by
  have herr := step_error hN hr hq he
  have hR := infNorm_pos hr
  have hR' : 0 < (infNorm r:ℤ) := by exact_mod_cast hR
  have hcoord (i : Fin d) : (p i).natAbs ≤ B d N := by
    have heq : (infNorm r:ℤ)*p i = q*r i-residual q r p i := by unfold residual; ring
    have h := congrArg Int.natAbs heq
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h
    have hsub := Int.natAbs_sub_le (q*r i) (residual q r p i)
    rw [Int.natAbs_mul,← h] at hsub
    have h1 := Nat.mul_le_mul hq (coord_le_inf r i)
    have h2 := residual_lt hN hr herr i
    have hQ := Q_pos d hN
    rw [B_eq]
    by_contra! hbad
    have h3 := Nat.mul_lt_mul_of_pos_left hbad hR
    nlinarith only [hsub,h1,h2,h3,Nat.mul_le_mul_left (infNorm r) (show 1 ≤ Q d N by omega)]
  refine ⟨hq0,infNorm_le _ _ hcoord,fun i => ?_,?_⟩
  · have hh := herr i
    nlinarith only [hh]
  · have hsub : live (residual q r p) ⊆ live r := by
      intro i hi
      simp only [live,mem_filter,mem_univ,true_and] at hi ⊢
      intro hz
      exact hi (residual_zero_of_dvd hN hr herr i (hz ▸ dvd_zero _))
    have hd : d ≠ 0 := by intro hd; subst d; exact hr (funext fun i => Fin.elim0 i)
    have huniv : (univ : Finset (Fin d)).Nonempty := ⟨⟨0,Nat.pos_of_ne_zero hd⟩,mem_univ _⟩
    obtain ⟨i,hi,heq⟩ := exists_mem_eq_sup _ huniv (f := fun i => (r i).natAbs)
    change infNorm r = (r i).natAbs at heq
    have hri : r i ≠ 0 := by omega
    have hdiv : (infNorm r:ℤ) ∣ r i := by
      rw [heq,Int.natCast_natAbs]
      exact abs_dvd_self _
    have hh := residual_zero_of_dvd hN hr herr i hdiv
    refine ssubset_of_subset_of_ne hsub ?_
    intro he
    have hi' : i ∈ live r := by simp [live,hri]
    rw [← he] at hi'
    simp [live,hh] at hi'

#print axioms step_good
#print axioms rounded_bound
end PCTSP.FrankTardos
