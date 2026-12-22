module

public import PCTSP.GrowthBounds

@[expose] public section

/-! Explicit bit bounds, using a common input denominator and one extra
denominator bit per event. Bit counts here bound the numerator and
denominator separately; there is no assumption of unit-cost rationals. -/
namespace PCTSP.Growth
open Finset

def InputBits (b : ℕ) (x : ℚ) : Prop := x.num.natAbs < 2^b ∧ x.den < 2^b
def Fits (b : ℕ) (x : ℚ) : Prop :=
  ∃ n d : ℕ, n < 2^b ∧ 0 < d ∧ d < 2^b ∧ x = (n:ℚ) / d

variable {b : ℕ}

theorem InputBits.bound {x : ℚ} (h : InputBits b x) : x ≤ ((2^b:ℕ):ℚ) := by
  have hn : x.num ≤ ((2^b:ℕ):ℤ) := by
    have := h.1
    omega
  have hd : (1:ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  calc
    x = x.num / (x.den:ℚ) := x.num_div_den.symm
    _ ≤ _ := (div_le_iff₀ (by linarith : 0 < (x.den:ℚ))).mpr
      ((show (x.num : ℚ) ≤ ((2^b:ℕ):ℚ) by exact_mod_cast hn).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) hd))

theorem Grid.fromDen {x : ℚ} {D : ℕ} (h : x.den ∣ D) : Grid D x := by
  obtain ⟨k,rfl⟩ := h
  have he : x * (x.den:ℚ) = x.num :=
    ((eq_div_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).mp x.num_div_den.symm)
  refine ⟨x.num * k,?_⟩
  rw [Nat.cast_mul,← mul_assoc,he,Int.cast_mul,Int.cast_natCast]

theorem commonDen {A : Type} [Fintype A] (x : A → ℚ) (h : ∀ a, InputBits b (x a)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(b*Fintype.card A) ∧ ∀ a, Grid D (x a) := by
  let d := fun a => (x a).den
  refine ⟨∏ a, d a, prod_pos fun a _ => (x a).den_pos, ?_,
    fun a => Grid.fromDen (dvd_prod_of_mem d (mem_univ a))⟩
  have hle : (∏ a, d a) ≤ ∏ _ : A, (2:ℕ)^b :=
    prod_le_prod fun a _ => (h a).2.le
  simpa only [prod_const,card_univ,pow_mul] using hle

variable {V E : Type} [Fintype V] [Fintype E] {c : E → ℚ} {β : V → ℚ}

theorem scale_bits (hc : ∀ e, InputBits b (c e)) (hb : ∀ v, InputBits b (β v)) :
    ∃ D : ℕ, D ≤ 2^(b * (Fintype.card E + Fintype.card V)) ∧ Scale c β D (2^b) := by
  have h : ∀ a, InputBits b (Sum.elim c β a) := by
    rintro (e|v)
    · exact hc e
    exact hb v
  obtain ⟨D,hpos,hu,hg⟩ := commonDen _ h
  rw [Fintype.card_sum] at hu
  exact ⟨D,hu,hpos,fun e => hg (.inl e),fun v => hg (.inr v),
    fun e => (hc e).bound,fun v => (hb v).bound⟩

theorem Encoded.fits {D j i L : ℕ} {x : ℚ}
    (h : Encoded (D*2^i) ((i+1)*2^b) x) (hD : 0 < D) (hu : D ≤ 2^j)
    (hl : (i+1) + b + (j+i) ≤ L) : Fits L x := by
  obtain ⟨k,hk,hb,he⟩ := h
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hn : n ≤ (i+1) * 2^b * (D*2^i) := by exact_mod_cast hb
  have hd : D * 2^i ≤ 2^(j+i) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hu
  have hd' : D * 2^i ≠ 0 := by positivity
  have h1 : (i+1) * 2^b < (2:ℕ)^(i+1+b) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (by positivity)
  have h2 : (2:ℕ)^((i+1)+b+(j+i)) ≤ 2^L := Nat.pow_le_pow_right (by decide) hl
  refine ⟨n,D*2^i,?_,Nat.pos_of_ne_zero hd',?_,?_⟩
  · apply lt_of_lt_of_le _ h2
    rw [pow_add]
    exact hn.trans_lt ((Nat.mul_lt_mul_of_pos_right h1 (Nat.pos_of_ne_zero hd')).trans_le
      (Nat.mul_le_mul_left _ hd))
  · exact hd.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · rw [eq_div_iff (by exact_mod_cast hd' : ((D*2^i:ℕ):ℚ) ≠ 0)]
    simpa only [Int.cast_natCast] using he

variable [DecidableEq V] [DecidableEq E] {g : Graph V E} {Q : Finset V} {flag : Bool}

/-- Polynomial per-coordinate bit bound for each event in either growth. -/
theorem Trail.bits {i : ℕ} {s : Run g Q flag c β} (p : Trail i s)
    (hc : ∀ e, InputBits b (c e)) (hb : ∀ v, InputBits b (β v)) :
    let L := 4 * Fintype.card V + 1 + b + b * (Fintype.card E + Fintype.card V)
    (∀ C, Fits L (s.p.elapsed C) ∧ Fits L (s.p.grow C) ∧ ∀ v, Fits L (s.p.pay C v)) ∧
    (∀ e, Fits L (s.p.load g e)) ∧ ∀ v, Fits L (s.p.spent v) := by
  obtain ⟨D,hD,sc⟩ := scale_bits hc hb
  obtain ⟨h1,h2,h3⟩ := p.coordinates sc
  let L := 4 * Fintype.card V + 1 + b + b * (Fintype.card E + Fintype.card V)
  have fit (x) (h : Encoded (D*2^i) ((i+1)*2^b) x) : Fits L x := by
    have := p.count
    apply h.fits sc.pos hD
    unfold L
    omega
  exact ⟨fun C => ⟨fit _ (h1 C).1,fit _ (h1 C).2.1,fun v => fit _ ((h1 C).2.2 v)⟩,
    fun e => fit _ (h2 e),fun v => fit _ (h3 v)⟩

end PCTSP.Growth
