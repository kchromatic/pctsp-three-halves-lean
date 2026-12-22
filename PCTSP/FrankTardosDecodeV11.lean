module

public import PCTSP.FrankTardosBasisV11

@[expose] public section

namespace PCTSP.FrankTardos
open Finset Matrix Cslib.Algorithms.LatticeReduction Cslib.LinearAlgebra
set_option maxHeartbeats 1500000

def orient {d : ℕ} (x : ZVec (d+1)) : ZVec (d+1) := if x 0 < 0 then -x else x

def decode {d : ℕ} (L : ℤ) (t : ZVec d) (x : ZVec (d+1)) : ℤ × ZVec d :=
  ((orient x) 0, fun i => ((orient x) 0*t i-(orient x) i.succ)/L)

theorem decode_good {d N : ℕ} (hN : 0 < N) {r : ZVec d} (hr : r ≠ 0)
    (x : ZVec (d+1)) (hx0 : x ≠ 0) (hx : ∀ i, (x i).natAbs ≤ Q d N)
    (hmem : ∃ q p, x = embed (D d N:ℤ) (rounded N r) q p) :
    StepGood N (B d N) r (decode (D d N) (rounded N r) x) := by
  let t := rounded N r
  let L := D d N
  obtain ⟨q,p,hp⟩ := hmem
  have hL : 0 < (L:ℤ) := by exact_mod_cast D_pos d hN
  have he0 : x 0 = q := by rw [hp,embed_zero]
  have hbound : Q d N < L := by have := Q_pos d hN; dsimp [L]; rw [D_eq]; nlinarith
  have hq : q ≠ 0 := by
    intro h
    have hall (i : Fin d) : p i = 0 := by
      have hc := hx i.succ
      change (x i.succ).natAbs ≤ Q d N at hc
      rw [hp,embed_succ,h,zero_mul,zero_sub,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at hc
      change L*(p i).natAbs ≤ Q d N at hc
      by_contra hn
      have hh := Nat.mul_le_mul_left L (show 1 ≤ (p i).natAbs by omega)
      omega
    apply hx0
    rw [hp]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [h,hall]
  unfold decode
  change StepGood N (B d N) r ((orient x) 0, fun i => ((orient x) 0*t i-(orient x) i.succ)/(L:ℤ))
  by_cases hneg : q < 0
  · have hxo : orient x = -x := by simp [orient,he0,hneg]
    rw [hxo]
    have hp' : (fun i => ((-x) 0*t i-(-x) i.succ)/(L:ℤ)) = -p := by
      funext i
      simp only [Pi.neg_apply,hp,embed_zero,embed_succ]
      apply Int.ediv_eq_of_eq_mul_right (ne_of_gt hL)
      ring
    rw [hp',Pi.neg_apply,he0]
    apply step_good hN hr (q := -q) (p := -p)
    · omega
    · have hh := hx 0; rw [hp,embed_zero] at hh; simpa using hh
    · intro i
      have hh := hx i.succ; rw [hp,embed_succ] at hh
      simp only [Pi.neg_apply,t]
      rw [show -q*rounded N r i-(L:ℤ)* -p i = -(q*rounded N r i-(L:ℤ)*p i) by ring,Int.natAbs_neg]
      exact hh
  · have hxo : orient x = x := by simp [orient,he0,hneg]
    rw [hxo,he0]
    have hp' : (fun i => (q*t i-x i.succ)/(L:ℤ)) = p := by
      funext i
      rw [hp,embed_succ]
      exact Int.ediv_eq_of_eq_mul_right (ne_of_gt hL) (by ring)
    rw [hp']
    apply step_good hN hr (by omega)
    · have hh := hx 0; rw [hp,embed_zero] at hh; exact hh
    · intro i
      have hh := hx i.succ; rw [hp,embed_succ] at hh; exact hh


#print axioms decode_good
end PCTSP.FrankTardos
