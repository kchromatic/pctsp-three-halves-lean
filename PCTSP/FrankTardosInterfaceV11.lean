module

public import Mathlib.Data.List.GetD
public import PCTSP.FrankTardosApproxV11

@[expose] public section

/-! The exact manuscript/RuntimeStrong magnitude bound and rational-list
interface. This module isolates correctness from the implementation of
the simultaneous approximation finder. -/
namespace PCTSP.FrankTardos
open Finset RuntimeStrong WTAP.Frontier
set_option maxHeartbeats 1500000

theorem B_formula (d N : ℕ) : B d N = 2^(d^2+3*d+1)*N^d := by
  unfold B K H
  rw [mul_pow,mul_pow,← pow_mul]
  have h : (4:ℕ)^d = 2^(2*d) := by rw [pow_mul]; rfl
  rw [h]
  -- combine three powers of the same base
  calc
    _ = (2:ℕ)^(1+d+2*d+d*d)*N^d := by simp only [pow_add,pow_one]; ring
    _ = _ := by congr 2; ring

theorem magnitude_bound {d N : ℕ} (hN : 0 < N) (hd : 2 ≤ d) :
    base N (B d N)^d ≤ ftMagnitude d N := by
  have hB : 0 < B d N := by rw [B_formula]; positivity
  have hbase : base N (B d N) ≤ 2*N*B d N := by
    unfold base
    have := Nat.mul_pos hN hB
    nlinarith only [this]
  calc
    _ ≤ (2*N*B d N)^d := Nat.pow_le_pow_left hbase _
    _ = 2^(d*(d^2+3*d+2))*N^(d*(d+1)) := by
      rw [B_formula]
      have h : 2*N*(2^(d^2+3*d+1)*N^d) = 2^(d^2+3*d+2)*N^(d+1) := by
        rw [show d^2+3*d+2 = (d^2+3*d+1)+1 by omega,pow_succ,pow_succ]
        ring
      rw [h,mul_pow,← pow_mul,← pow_mul]
      congr 2 <;> ring
    _ ≤ _ := by
      unfold ftMagnitude
      apply Nat.mul_le_mul
      · apply Nat.pow_le_pow_right (by decide)
        have hh : d*(d^2+3*d+2) ≤ 4*d^3 := by
          have haux : d^2+3*d+2 ≤ 4*d^2 := by nlinarith only [hd, Nat.mul_le_mul_left d hd]
          nlinarith only [Nat.mul_le_mul_left d haux]
        exact hh
      · apply Nat.pow_le_pow_right hN
        nlinarith

def compressVec {d : ℕ} (find : ∀ {d : ℕ}, ℕ → ZVec d → ℤ × ZVec d) (N : ℕ) (r : ZVec d) : ZVec d :=
  if N ≤ 1 then 0 else compress N (B d N) (find N) d r

theorem compressVec_bound {find : ∀ {d : ℕ}, ℕ → ZVec d → ℤ × ZVec d}
    (hfind : GoodFinder find B) {d N : ℕ} (hN : 0 < N) (r : ZVec d) (i : Fin d) :
    (compressVec find N r i).natAbs ≤ ftMagnitude d N := by
  by_cases hn : N ≤ 1
  · simp [compressVec,hn]
  · have hb := compress_bound (find N) (fun r hr => hfind r hN hr) hN d r i
    unfold compressVec
    rw [if_neg hn]
    by_cases hd : 2 ≤ d
    · have hsmall : (compress N (B d N) (find N) d r i).natAbs ≤ N * (compress N (B d N) (find N) d r i).natAbs := by
        simpa using Nat.mul_le_mul_right (compress N (B d N) (find N) d r i).natAbs hN
      exact hsmall.trans (hb.le.trans (magnitude_bound hN hd))
    · have hd1 : d = 1 := by have := i.isLt; omega
      subst d
      have hh : (compress N (B 1 N) (find N) 1 r i).natAbs ≤ B 1 N := by
        simp only [pow_one,base] at hb
        by_contra! h
        have hbad := Nat.mul_lt_mul_of_pos_left h hN
        omega
      apply hh.trans
      rw [B_formula,ftMagnitude]
      norm_num
      nlinarith only [show 2 ≤ N by omega, Nat.mul_le_mul_left N (show 2 ≤ N by omega),
        Nat.mul_le_mul_left N (show 1 ≤ N by omega), Nat.mul_le_mul_left (N^2) (show 2 ≤ N by omega)]

theorem compressVec_sign {find : ∀ {d : ℕ}, ℕ → ZVec d → ℤ × ZVec d}
    (hfind : GoodFinder find B) {d N : ℕ} (hN : 0 < N) (r b : ZVec d) (hb : oneNorm b < N) :
      (dot r b ≤ 0 ↔ dot (compressVec find N r) b ≤ 0) ∧
      (0 ≤ dot r b ↔ 0 ≤ dot (compressVec find N r) b) := by
  by_cases hn : N ≤ 1
  · have hb0 : b = 0 := by
      funext i
      have hi := single_le_sum (f := fun j => (b j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
      change (b i).natAbs ≤ oneNorm b at hi
      change b i = 0
      omega
    simp [hb0,compressVec,hn,dot]
  · rw [compressVec,if_neg hn]
    exact compress_sign (find N) (fun r hr => hfind r hN hr) hN d r (live_card_le r) b hb

def asVec {α : Type} [Zero α] (xs : List α) : Fin xs.length → α := fun i => xs.getD i.val 0

def clearedVec (xs : List ℚ) : ZVec xs.length := fun i => (Active.clear xs).getD i.val 0

def compressed (find : ∀ {d : ℕ}, ℕ → ZVec d → ℤ × ZVec d) (x : FTInput) : Weights :=
  let a := compressVec find x.1 (clearedVec (x.2.1 ++ x.2.2))
  (List.ofFn fun i : Fin x.2.1.length => (a (Fin.cast (List.length_append ..).symm (Fin.castAdd x.2.2.length i)):ℚ),
    List.ofFn fun i : Fin x.2.2.length => (a (Fin.cast (List.length_append ..).symm (Fin.natAdd x.2.1.length i)):ℚ))

theorem listDot {α : Type} [AddCommMonoid α] {β : Type} [Zero β] {γ : Type} [Zero γ]
    (f : β → γ → α) (xs : List β) (zs : List γ) (h : xs.length = zs.length) :
    (List.zipWith f xs zs).sum = ∑ i : Fin xs.length, f (xs.getD i.val 0) (zs.getD i.val 0) := by
  have hx : xs = List.ofFn (asVec xs) := by
    apply List.ext_getElem
    · simp
    · intro n hn hm
      simp only [List.getElem_ofFn,asVec]
      rw [List.getD_eq_getElem _ _ hn]
  have hz : zs = List.ofFn (fun i : Fin xs.length => zs.getD i.val 0) := by
    apply List.ext_getElem
    · simp [h]
    · intro n hn hm
      rw [List.getElem_ofFn,List.getD_eq_getElem _ _ hn]
  conv_lhs => rw [hx,hz]
  rw [List.ofFn_eq_map,List.ofFn_eq_map,List.zipWith_map,List.zipWith_self,← List.ofFn_eq_map]
  exact (List.sum_ofFn (f := fun i : Fin xs.length => f (asVec xs i) (zs.getD i.val 0)))

theorem listNorm (zs : List ℤ) :
    (zs.map Int.natAbs).sum = ∑ i : Fin zs.length, (zs.getD i.val 0).natAbs := by
  have h : zs = List.ofFn (asVec zs) := by
    apply List.ext_getElem
    · simp
    · intro n hn hm
      simp only [List.getElem_ofFn,asVec]
      rw [List.getD_eq_getElem _ _ hn]
  conv_lhs => rw [h]
  rw [List.map_ofFn]; exact List.sum_ofFn

/-- Output lists use the exact weight-interface dimensions and certify
the original rational comparisons, not only integer comparisons. -/
theorem compressed_correct {find : ∀ {d : ℕ}, ℕ → ZVec d → ℤ × ZVec d}
    (hfind : GoodFinder find B) : FTCorrect (compressed find) := by
  intro N xs hN
  let r := clearedVec (xs.1 ++ xs.2)
  let a := compressVec find N r
  let d := (xs.1 ++ xs.2).length
  let ys := compressed find (N,xs)
  have hy : ys.1++ys.2 = List.ofFn fun i : Fin d => (a i:ℚ) := by
    change (List.ofFn fun i : Fin xs.1.length => (a (Fin.cast (List.length_append ..).symm (Fin.castAdd xs.2.length i)):ℚ)) ++
      (List.ofFn fun i : Fin xs.2.length => (a (Fin.cast (List.length_append ..).symm (Fin.natAdd xs.1.length i)):ℚ)) = _
    apply List.ext_getElem
    · simp [d]
    · intro n hn hm
      by_cases h : n < xs.1.length
      · rw [List.getElem_append_left (by simpa using h),List.getElem_ofFn,List.getElem_ofFn]
        congr 2
      · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h),List.getElem_ofFn,List.getElem_ofFn]
        congr 2
        apply Fin.ext
        simp
        omega
  have hl₁ : ys.1.length = xs.1.length := by simp [ys,compressed]
  have hl₂ : ys.2.length = xs.2.length := by simp [ys,compressed]
  refine ⟨hl₁,hl₂,?_,?_⟩
  · intro q hq
    have hh := List.mem_append.mpr hq
    rw [hy] at hh
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    simp only [Rat.den_intCast,Rat.num_intCast]
    exact ⟨True.intro,by simpa only [d,List.length_append] using compressVec_bound hfind hN r i⟩
  · intro z hz₁ hz₂ hz
    let zs := z.1++z.2
    have hlen : zs.length = d := by simp [zs,d,hz₁,hz₂]
    let b : ZVec d := fun i => zs.getD i.val 0
    have hnorm : oneNorm b = ftNorm z := by
      unfold oneNorm ftNorm
      rw [← List.sum_append,← List.map_append]
      have hh := listNorm zs
      rw [hh]
      exact Fintype.sum_equiv (finCongr hlen.symm) _ _ (by intro i; rfl)
    have hdotX : (dot r b:ℚ) = (scale (xs.1++xs.2):ℚ)*ftDot xs z := by
      unfold ftDot
      rw [← List.sum_append,← List.zipWith_append hz₁.symm]
      rw [listDot _ _ _ hlen.symm]
      simp only [dot,Int.cast_sum,Int.cast_mul,r,clearedVec,Active.clear_get,b,zs,mul_assoc,← mul_sum]
    have hlen' : (ys.1++ys.2).length = zs.length := by simp [zs,hl₁,hl₂,hz₁,hz₂]
    have hdotY : (dot a b:ℚ) = ftDot ys z := by
      unfold ftDot
      rw [← List.sum_append,← List.zipWith_append (hl₁.trans hz₁.symm),hy]
      have hlen'' : (List.ofFn fun i : Fin d => (a i:ℚ)).length = zs.length := by simpa only [List.length_ofFn] using hlen.symm
      rw [listDot _ _ _ hlen'']
      simp only [dot,Int.cast_sum,Int.cast_mul]
      exact Fintype.sum_equiv (finCongr (List.length_ofFn ..).symm) _ _ (by
        intro i
        rw [List.getD_eq_getElem _ _ (by simpa [d] using i.isLt),List.getElem_ofFn]
        rfl)
    have hs := compressVec_sign hfind hN r b (by rwa [hnorm])
    have hscale : 0 < (scale (xs.1++xs.2):ℚ) := by exact_mod_cast (scale_spec _).1
    have hx₀ : dot r b ≤ 0 ↔ ftDot xs z ≤ 0 := by
      have hz : (scale (xs.1++xs.2):ℚ)*ftDot xs z ≤ 0 ↔ ftDot xs z ≤ 0 := by
        constructor
        · exact fun h => nonpos_of_mul_nonpos_right h hscale
        · exact mul_nonpos_of_nonneg_of_nonpos hscale.le
      rw [← hz,← hdotX]
      exact_mod_cast Iff.rfl
    have hx₁ : 0 ≤ dot r b ↔ 0 ≤ ftDot xs z := by
      have hz : 0 ≤ (scale (xs.1++xs.2):ℚ)*ftDot xs z ↔ 0 ≤ ftDot xs z := by
        constructor
        · exact fun h => nonneg_of_mul_nonneg_right h hscale
        · exact mul_nonneg hscale.le
      rw [← hz,← hdotX]
      exact_mod_cast Iff.rfl
    have hy₀ : dot a b ≤ 0 ↔ ftDot ys z ≤ 0 := by rw [← hdotY]; exact_mod_cast Iff.rfl
    have hy₁ : 0 ≤ dot a b ↔ 0 ≤ ftDot ys z := by rw [← hdotY]; exact_mod_cast Iff.rfl
    exact ⟨hx₀.symm.trans (hs.1.trans hy₀),hx₁.symm.trans (hs.2.trans hy₁)⟩

#print axioms compressed_correct
end PCTSP.FrankTardos
