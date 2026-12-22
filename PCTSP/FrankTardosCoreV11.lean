module

public import PCTSP.RuntimeStrongV10

@[expose] public section

/-! A constructive lexicographic compression from bounded simultaneous
approximation. Unlike the external Frank--Tardos premise, only the local
approximation step is assumed; the entire sign-preserving recursion is proved. -/
namespace PCTSP.FrankTardos
open Finset
set_option maxHeartbeats 1500000

abbrev ZVec (d : ℕ) := Fin d → ℤ

def infNorm {d : ℕ} (a : ZVec d) : ℕ := univ.sup fun i => (a i).natAbs

def oneNorm {d : ℕ} (a : ZVec d) : ℕ := ∑ i, (a i).natAbs

def dot {d : ℕ} (a b : ZVec d) : ℤ := ∑ i, a i * b i

def live {d : ℕ} (a : ZVec d) : Finset (Fin d) := univ.filter fun i => a i ≠ 0

def residual {d : ℕ} (q : ℤ) (r p : ZVec d) : ZVec d := fun i => q*r i-(infNorm r:ℤ)*p i

theorem coord_le_inf {d : ℕ} (a : ZVec d) (i : Fin d) :
    (a i).natAbs ≤ infNorm a := Finset.le_sup (f := fun j => (a j).natAbs) (mem_univ i)

theorem infNorm_le {d : ℕ} (a : ZVec d) (B : ℕ) (h : ∀ i, (a i).natAbs ≤ B) :
    infNorm a ≤ B := Finset.sup_le fun i _ => h i

theorem infNorm_pos {d : ℕ} {r : ZVec d} (hr : r ≠ 0) : 0 < infNorm r := by
  by_contra! h
  apply hr
  funext i
  have := coord_le_inf r i
  change r i = 0
  omega

theorem live_card_le {d : ℕ} (r : ZVec d) : (live r).card ≤ d := by
  have := card_le_univ (live r)
  simpa using this

theorem eq_zero_of_live_empty {d : ℕ} {r : ZVec d} (h : (live r).card = 0) : r = 0 := by
  funext i
  have hnil := card_eq_zero.mp h
  by_contra hh
  have : i ∈ live r := by simp only [live,mem_filter,mem_univ,true_and]; exact hh
  rw [hnil] at this
  simp at this

theorem dot_natAbs_le {d : ℕ} (a b : ZVec d) : (dot a b).natAbs ≤ infNorm a * oneNorm b := by
  have h1 : (∑ i, a i*b i).natAbs ≤ ∑ i, (a i*b i).natAbs := by
    induction (univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  unfold dot oneNorm
  calc
    _ ≤ ∑ i, (a i*b i).natAbs := h1
    _ ≤ ∑ i, infNorm a * (b i).natAbs := sum_le_sum fun i _ => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_right _ (coord_le_inf a i)
    _ = _ := by rw [mul_sum]

theorem dot_residual {d : ℕ} (q : ℤ) (r p b : ZVec d) :
    dot (residual q r p) b = q * dot r b - (infNorm r : ℤ) * dot p b := by
  simp only [dot,residual,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]

def StepGood {d : ℕ} (N B : ℕ) (r : ZVec d) (qp : ℤ × ZVec d) : Prop :=
  0 < qp.1 ∧ infNorm qp.2 ≤ B ∧
  (∀ i, N * (residual qp.1 r qp.2 i).natAbs ≤ infNorm r) ∧
  (live (residual qp.1 r qp.2) ⊂ live r)

def GoodFinder (find : ∀ {d : ℕ}, ℕ → ZVec d → ℤ × ZVec d) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ {d N : ℕ} (r : ZVec d), 0 < N → r ≠ 0 → StepGood N (B d N) r (find N r)

theorem dot_sign_nonzero {d N B : ℕ} {r p : ZVec d} {q : ℤ}
    (hr : r ≠ 0) (hstep : StepGood N B r (q,p)) {b : ZVec d} (hb : oneNorm b < N)
    (hp : dot p b ≠ 0) :
    (dot r b ≤ 0 ↔ dot p b ≤ 0) ∧ (0 ≤ dot r b ↔ 0 ≤ dot p b) := by
  obtain ⟨hq,_,herr,_⟩ := hstep
  have hR : 0 < infNorm r := infNorm_pos hr
  have hs : N * (dot (residual q r p) b).natAbs < infNorm r * N := by
    calc
      _ ≤ N * (infNorm (residual q r p) * oneNorm b) := Nat.mul_le_mul_left _ (dot_natAbs_le _ _)
      _ = (N * infNorm (residual q r p)) * oneNorm b := by ring
      _ ≤ infNorm r * oneNorm b := Nat.mul_le_mul_right _ (by
        unfold infNorm
        -- choose a maximum coordinate, including the empty-dimension case
        by_cases hd : d = 0
        · subst d; simp
        · have huniv : (univ : Finset (Fin d)).Nonempty := by
            exact ⟨⟨0,Nat.pos_of_ne_zero hd⟩,mem_univ _⟩
          obtain ⟨i,hi,he⟩ := exists_mem_eq_sup _ huniv (f := fun j => (residual q r p j).natAbs)
          rw [he]
          exact herr i)
      _ < _ := Nat.mul_lt_mul_of_pos_left hb hR
  have he : (dot (residual q r p) b).natAbs < infNorm r := by
    by_contra! hn
    exact (not_le_of_gt hs) (by nlinarith only [Nat.mul_le_mul_left N hn])
  have heq := dot_residual q r p b
  have hR' : 0 < (infNorm r : ℤ) := by exact_mod_cast hR
  by_cases hh : 0 < dot p b
  · have h1 : 0 < dot r b := by
      have hp1 : 1 ≤ dot p b := by omega
      have hA : (infNorm r : ℤ) ≤ (infNorm r : ℤ)*dot p b := by simpa using mul_le_mul_of_nonneg_left hp1 hR'.le
      have hE : -(infNorm r : ℤ) < dot (residual q r p) b := by omega
      have hmul : 0 < q*dot r b := by omega
      exact pos_of_mul_pos_right hmul hq.le
    simp [not_le_of_gt hh,not_le_of_gt h1,hh.le,h1.le]
  · have hp1 : dot p b ≤ -1 := by omega
    have h1 : dot r b < 0 := by
      have hA : (infNorm r : ℤ)*dot p b ≤ -(infNorm r : ℤ) := by simpa using mul_le_mul_of_nonneg_left hp1 hR'.le
      have hE : dot (residual q r p) b < (infNorm r : ℤ) := by omega
      have hmul : q*dot r b < 0 := by omega
      exact neg_of_mul_neg_right hmul hq.le
    simp [h1.le,h1.not_ge,show dot p b ≤ 0 by omega,show ¬ 0 ≤ dot p b by omega]

theorem dot_sign_zero {d N B : ℕ} {r p : ZVec d} {q : ℤ}
    (hstep : StepGood N B r (q,p)) {b : ZVec d} (hp : dot p b = 0) :
    (dot r b ≤ 0 ↔ dot (residual q r p) b ≤ 0) ∧
      (0 ≤ dot r b ↔ 0 ≤ dot (residual q r p) b) := by
  have hq := hstep.1
  rw [dot_residual,hp,mul_zero,sub_zero]
  constructor <;> constructor <;> intro h
  · exact mul_nonpos_of_nonneg_of_nonpos hq.le h
  · exact nonpos_of_mul_nonpos_right h hq
  · exact mul_nonneg hq.le h
  · exact nonneg_of_mul_nonneg_right h hq

/-- The factor 2 gives sufficient margin for all signed tests of norm < N. -/
def base (N B : ℕ) : ℕ := N*B+1

/-- This recursion never unfolds a list of test vectors; each iteration makes
one simultaneous approximation call and removes at least one live coordinate. -/
def compress {d : ℕ} (N B : ℕ) (find : ZVec d → ℤ × ZVec d) : ℕ → ZVec d → ZVec d
  | 0, _ => 0
  | k+1, r =>
      if r = 0 then 0 else
      let qp := find r
      fun i => (base N B:ℤ)^k * qp.2 i + compress N B find k (residual qp.1 r qp.2) i

theorem compress_bound {d N B : ℕ} (find : ZVec d → ℤ × ZVec d)
    (hfind : ∀ r, r ≠ 0 → StepGood N B r (find r)) (hN : 0 < N) :
    ∀ k (r : ZVec d) i, N * (compress N B find k r i).natAbs < base N B ^ k := by
  intro k
  induction k with
  | zero => simp [compress]
  | succ k ih =>
    intro r i
    by_cases h : r = 0
    · simp [compress,h,base]
    · simp only [compress,h,↓reduceIte]
      have hp := (coord_le_inf (find r).2 i).trans (hfind r h).2.1
      have ht := ih (residual (find r).1 r (find r).2) i
      have hsum := Int.natAbs_add_le ((base N B:ℤ)^k * (find r).2 i)
        (compress N B find k (residual (find r).1 r (find r).2) i)
      rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hsum
      have hmul := Nat.mul_le_mul_left N hsum
      have hcoeff := Nat.mul_le_mul_left (N * base N B^k) hp
      have hpos : 0 < base N B ^ k := by unfold base; positivity
      rw [pow_succ]
      unfold base at *
      nlinarith only [hmul,hcoeff,ht,hpos]

theorem compress_inf_bound {d N B : ℕ} (find : ZVec d → ℤ × ZVec d)
    (hfind : ∀ r, r ≠ 0 → StepGood N B r (find r)) (hN : 0 < N)
    (k : ℕ) (r : ZVec d) :
    N * infNorm (compress N B find k r) < base N B ^ k := by
  by_cases hd : d = 0
  · subst d; simp [infNorm,base]
  · have huniv : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hd⟩,mem_univ _⟩
    obtain ⟨i,hi,he⟩ := exists_mem_eq_sup _ huniv (f := fun i => (compress N B find k r i).natAbs)
    unfold infNorm
    rw [he]
    exact compress_bound find hfind hN k r i

theorem compress_sign {d N B : ℕ} (find : ZVec d → ℤ × ZVec d)
    (hfind : ∀ r, r ≠ 0 → StepGood N B r (find r)) (hN : 0 < N) :
    ∀ k (r : ZVec d), (live r).card ≤ k → ∀ b : ZVec d, oneNorm b < N →
      (dot r b ≤ 0 ↔ dot (compress N B find k r) b ≤ 0) ∧
      (0 ≤ dot r b ↔ 0 ≤ dot (compress N B find k r) b) := by
  intro k
  induction k with
  | zero =>
    intro r hr b hb
    have hr0 := eq_zero_of_live_empty (by omega : (live r).card = 0)
    simp [hr0,compress]
  | succ k ih =>
    intro r hr b hb
    by_cases h : r = 0
    · simp [compress,h]
    · let q := (find r).1
      let p := (find r).2
      let r' := residual q r p
      have hs : StepGood N B r (q,p) := hfind r h
      have hr' : (live r').card ≤ k := by
        have := card_lt_card hs.2.2.2
        exact Nat.lt_succ_iff.mp (this.trans_le hr)
      have ht := ih r' hr' b hb
      have hdecomp : dot (compress N B find (k+1) r) b =
          (base N B:ℤ)^k * dot p b + dot (compress N B find k r') b := by
        simp only [compress,h,↓reduceIte,dot,mul_add,add_mul,sum_add_distrib,mul_assoc,← mul_sum,q,p,r']
      have hsmall : (dot (compress N B find k r') b).natAbs < base N B ^ k := by
        calc
          _ ≤ infNorm (compress N B find k r') * oneNorm b := dot_natAbs_le _ _
          _ ≤ N * infNorm (compress N B find k r') := by
            rw [mul_comm N]; exact Nat.mul_le_mul_left _ hb.le
          _ < _ := compress_inf_bound find hfind hN k r'
      have hm : 0 < (base N B:ℤ)^k := by unfold base; positivity
      have hsmall' : |dot (compress N B find k r') b| < (base N B:ℤ)^k := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hsmall
      by_cases hp : dot p b = 0
      · have hz := dot_sign_zero hs hp
        rw [hdecomp,hp,mul_zero,zero_add]
        exact ⟨hz.1.trans ht.1,hz.2.trans ht.2⟩
      · have hsign := dot_sign_nonzero h hs hb hp
        rw [hdecomp]
        by_cases hp0 : 0 < dot p b
        · have hp1 : 1 ≤ dot p b := by omega
          have hmul : (base N B:ℤ)^k ≤ (base N B:ℤ)^k * dot p b := by simpa using mul_le_mul_of_nonneg_left hp1 hm.le
          have hpos : 0 < (base N B:ℤ)^k * dot p b + dot (compress N B find k r') b := by
            have := (abs_lt.mp hsmall').1; linarith
          simp [not_le_of_gt hp0,hp0.le,not_le_of_gt hpos,hpos.le] at hsign ⊢
          exact hsign
        · have hp1 : dot p b ≤ -1 := by omega
          have hmul : (base N B:ℤ)^k * dot p b ≤ -(base N B:ℤ)^k := by simpa using mul_le_mul_of_nonneg_left hp1 hm.le
          have hneg : (base N B:ℤ)^k * dot p b + dot (compress N B find k r') b < 0 := by
            have := (abs_lt.mp hsmall').2; linarith
          simp [show dot p b ≤ 0 by omega,show ¬ 0 ≤ dot p b by omega,hneg.le,hneg.not_ge] at hsign ⊢
          exact hsign

#print axioms compress_sign
#print axioms compress_inf_bound
end PCTSP.FrankTardos
