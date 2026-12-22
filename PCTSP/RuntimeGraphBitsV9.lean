module

public import PCTSP.RuntimeGraphOpsSpecV9
public import PCTSP.GrowthBits

@[expose] public section

/-! Exact tape-width bridge for polynomially many materialized rational
coordinates. A mathematical numerator/denominator bound converts into a
binary encoding length; conversely the actual input tape bounds the
rational coordinate magnitudes. -/
namespace PCTSP.RuntimeGraphOps
open Turing.MultiTapeTM WTAP.Frontier.Flow

theorem rat_bits {b : ℕ} {q : ℚ} (h : Growth.InputBits b q) :
    (encRat q).length ≤ 3*b+6 := by
  have hh := length_encRat_le q h.1.le h.2.le
  rw [Nat.size_pow] at hh
  omega

theorem inputBits_of_length (q : ℚ) (b : ℕ) (h : (encRat q).length ≤ b) :
    Growth.InputBits b q := by
  have hp : (2:ℕ)^(encRat q).length ≤ 2^b := Nat.pow_le_pow_right (by decide) h
  exact ⟨(natAbs_num_lt_two_pow_length_encRat q).trans_le hp,
    (den_lt_two_pow_length_encRat q).trans_le hp⟩

theorem ratList_bits (xs : List ℚ) {b : ℕ} (h : ∀ q ∈ xs, Growth.InputBits b q) :
    (ratListEnc xs).length ≤ xs.length * (2*(3*b+6)+1) := by
  exact length_encList_le encRat xs (b := 3*b+6) (fun q hq => rat_bits (h q hq))

theorem ratList_inputBits (xs : List ℚ) {b : ℕ} (h : (ratListEnc xs).length ≤ b) :
    ∀ q ∈ xs, Growth.InputBits b q :=
  fun q hq => inputBits_of_length q b ((length_le_encList_of_mem encRat hq).trans h)

theorem values_bits {A : Type} {n b : ℕ} (k : A ≃ Fin n) (z : A → ℚ)
    (h : ∀ a, Growth.InputBits b (z a)) :
    (ratListEnc (values k z)).length ≤ n*(2*(3*b+6)+1) := by
  have hh := ratList_bits (values k z) (b := b) (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact h _)
  simpa only [values_length] using hh

theorem values_inputBits {A : Type} {n b : ℕ} (k : A ≃ Fin n) (z : A → ℚ)
    (h : (ratListEnc (values k z)).length ≤ b) : ∀ a, Growth.InputBits b (z a) := by
  intro a
  apply ratList_inputBits _ h
  exact List.mem_ofFn.mpr ⟨k a,by simp⟩

theorem mask_bits (s : List Bool) : (maskEnc s).length = 3*s.length := RuntimePrune.mask_length_enc s

theorem masks_bits (s : List (List Bool)) {n : ℕ} (h : ∀ t ∈ s, t.length ≤ n) :
    (encList maskEnc s).length ≤ s.length * (6*n+1) := by
  have hh := length_encList_le maskEnc s (b:=3*n) (fun t ht => by rw [mask_bits]; have := h t ht; omega)
  convert hh using 1 <;> ring

#print axioms values_bits
end PCTSP.RuntimeGraphOps
