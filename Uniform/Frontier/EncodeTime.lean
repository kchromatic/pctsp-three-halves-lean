module

public import CslibFrontier.Foundations.Data.Nat.BinarySize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import Uniform.Frontier.Output

@[expose] public section


/-!
Cost of encoding a distribution. LCM uses only additive growth in bit
length. Padding binary words uses the bit length as a unary loop bound.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

private theorem lcm_size (a b : ℕ) : (a.lcm b).size ≤ a.size + b.size := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  exact Nat.size_le.mpr ((Nat.lcm_le_mul (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)).trans_lt
    (Nat.size_le.mp (Nat.size_mul_le a b)))

theorem common_time : ComputableInPolyTime common wEnc encNat := by
  have fold : ComputableInPolyTime (fun xs : List ℕ => xs.foldl Nat.lcm 1)
      (encList encNat) encNat := by
    have pair := fst (encProd (encList encNat) encNat) encNat
    refine foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
      (encB := encNat) (par := fun xs : List ℕ => xs) (list := fun xs => xs)
      (step := fun _ => Nat.lcm) id' id' (const 1) (binary_lcm' pair.snd' (snd _ _))
      (growth := fun xs => (encList encNat xs).length) .self ?_
    intro xs acc y mem
    have h := length_le_encList_of_mem encNat mem
    simp only [encNat_apply,Nat.size_eq_bits_len] at h ⊢
    have := lcm_size acc y
    omega
  exact fold.comp (.map rat_den)

theorem digits_time : ComputableInPolyTime digits encNat encUnary := by
  have h := (id' (encIn := encNat)).decide_eq' (const 0)
  apply (h.ite (const 1) binary_size).of_enc_eq
  intro n
  by_cases hn : n = 0
  · subst n
    rfl
  · have eq : digits n = n.size :=
      Nat.le_antisymm (Nat.lt_size.mpr (Nat.log2_self_le hn))
        (Nat.size_le.mpr Nat.lt_log2_self)
    simp [hn,eq]

theorem unary_time : ComputableInPolyTime unary encUnary keyEnc :=
  (listAppend encBool).comp ((replicate id' (const true)).prod (const [false]))

theorem word_time {α : Type} {enc : α ↪ Tape} {k n : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun x => word (k x) (n x)) enc keyEnc := by
  have h := listTabulate (g := fun a j => (n a).testBit j) hk
    (binary_testBit (hn.comp (fst _ _)) (snd _ _))
  apply h.of_enc_eq
  intro x
  exact congrArg keyEnc (tabulate (fun _ => rfl)).symm

theorem field_time : ComputableInPolyTime field encNat keyEnc :=
  (listAppend encBool).comp ((unary_time.comp digits_time).prod (word_time digits_time id'))

theorem numerator_time {α : Type} {enc : α ↪ Tape} {d : α → ℕ} {q : α → ℚ}
    (hd : ComputableInPolyTime d enc encNat) (hq : ComputableInPolyTime q enc encRat) :
    ComputableInPolyTime (fun x => numerator (d x) (q x)) enc encNat :=
  intBin_natAbs.comp (rat_num.comp (rat_mul.comp ((rat_natCast.comp hd).prod hq)))

theorem write_time : ComputableInPolyTime (fun x : ℕ × Data => write x.1 x.2)
    (encProd encNat tableEnc) encBits := by
  have denom := fst encNat tableEnc
  have table := snd encNat tableEnc
  have len := (length_list keyEnc).comp table.fst'
  have head := (listAppend encBool).comp ((field_time.comp denom).prod (unary_time.comp len))
  have x := fst (encProd encNat tableEnc) encUnary
  have j := snd (encProd encNat tableEnc) encUnary
  have key := listGetDWithInput (table.fst'.comp x) j []
  have wt := listGetDWithInput (table.snd'.comp x) j 0
  have d := denom.comp x
  have w := word_time (digits_time.comp d) (numerator_time d wt)
  have tail := flatMapWithInput (f := fun a : ℕ × Data => fun i =>
    a.2.1.getD i [] ++ word (digits a.1) (numerator a.1 (a.2.2.getD i 0)))
    (range.comp len) ((listAppend encBool).comp (key.prod w))
  exact (bits_encList_polyTime encBool).2.comp ((listAppend encBool).comp (head.prod tail))

theorem serialize_time : ComputableInPolyTime serialize tableEnc encBits :=
  write_time.comp ((common_time.comp (snd keysEnc wEnc)).prod id')

#print axioms serialize_time
end WTAP.Frontier.Codec
