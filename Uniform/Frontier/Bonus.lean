module

public import Uniform.Frontier.NumericSpec
public import Uniform.Frontier.LPTime

@[expose] public section


/-!
Evaluate a strong bonus on the integer grid. Two nonnegative sums
represent the positive and negative terms of the expanded differences.
Only the final subtraction is truncated. This handles the drop to zero
beyond the last entry of a short branch table.
-/
namespace WTAP.Frontier.ScheduleData
open WTAP.Time Schedule.Mode Turing.MultiTapeTM ComputableInPolyTime

def part (t : List ℕ) (D q k : ℕ) :=
  ((List.range 32).map fun j => t.getD (j+k) 0 * clip D q j).sum

def payout (t : List ℕ) (D q : ℕ) :=
  t.getD 0 0 * D + part t D q 1 - part t D q 0

theorem part_spec (t : Branch.Row) (D q k : ℕ) :
    part (Branch.table t) D q k =
      ∑ j ∈ Finset.range 32, Branch.rawP t (j+k) * clip D q j := by
  rw [part,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rfl

theorem payout_spec (t : Branch.Row) (D q : ℕ) :
    payout (Branch.table t) D q = (bonus t D q).toNat := by
  rw [payout,part_spec,part_spec,← Int.toNat_sub,bonus]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,sub_mul,Finset.sum_sub_distrib,
    add_sub_assoc,Nat.add_zero,Branch.rawP,Branch.entry,List.getD_eq_getElem?_getD]

abbrev curveEnc := encList encNat
variable {γ : Type} {src : γ ↪ Tape} {d q j : γ → ℕ} {t : γ → List ℕ}

theorem min_time {u v : γ → ℕ} (hu : ComputableInPolyTime u src encNat)
    (hv : ComputableInPolyTime v src encNat) :
    ComputableInPolyTime (fun z => min (u z) (v z)) src encNat := by
  apply ((binary_le' hu hv).ite hu hv).of_enc_eq
  intro z
  simp [min_def]

variable (ht : ComputableInPolyTime t src curveEnc)
    (hd : ComputableInPolyTime d src encNat) (hq : ComputableInPolyTime q src encNat)
include hd hq
theorem clip_time (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun z => clip (d z) (q z) (j z)) src encNat :=
  min_time hd (binary_sub' (binary_mul' (const 32) hq)
    (binary_mul' (unary_to_binary.comp hj) hd))

include ht
theorem part_time (k : ℕ) :
    ComputableInPolyTime (fun z => part (t z) (d z) (q z) k) src encNat := by
  have p := fst src encUnary
  have i := snd src encUnary
  have u := listGetDWithInput (ht.comp p) (unary_add.comp (i.prod (const k))) 0
  exact binary_sum.comp (listTabulate (g := fun z j => (t z).getD (j+k) 0 * clip (d z) (q z) j)
    (const 32) (binary_mul' u (clip_time (hd.comp p) (hq.comp p) i)))

theorem payout_time :
    ComputableInPolyTime (fun z => payout (t z) (d z) (q z)) src encNat :=
  binary_sub' (binary_add' (binary_mul' (listGetDWithInput ht (const 0) 0) hd)
    (part_time ht hd hq 1)) (part_time ht hd hq 0)

#print axioms payout_spec
#print axioms payout_time
end WTAP.Frontier.ScheduleData
