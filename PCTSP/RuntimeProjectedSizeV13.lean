module

public import PCTSP.RuntimeProjectedLoopV13

@[expose] public section

/-! The guard is inactive throughout a valid phase. Numerators and
denominators are bounded together, including zero total toll. -/
namespace PCTSP.RuntimeProjected
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDirection (Params paramsEnc)
open ProjectedBoxV12
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

open Growth

theorem grid_bits {x : ℚ} {D L : ℕ} (hD : 0 < D) (hx : Grid D x)
    (h0 : 0 ≤ x) (hL : x ≤ L) : InputBits ((L+1)*D).size x := by
  obtain ⟨z,hz⟩ := hx
  have he : x = Rat.divInt z D := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity)]
    exact hz
  have hd : x.den ≤ D := by
    rw [he]
    apply Nat.le_of_dvd hD
    exact_mod_cast Rat.den_dvd z D
  have hn : x.num.natAbs ≤ L * x.den := by
    have hu : (x.num : ℚ) ≤ (L : ℚ) * x.den := by
      rw [← Rat.mul_den_eq_num]
      exact mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)
    have hnum := Rat.num_nonneg.mpr h0
    have hi : x.num ≤ ((L * x.den : ℕ) : ℤ) := by exact_mod_cast hu
    omega
  have hb := Nat.lt_size_self ((L+1)*D)
  have hu := hn.trans (Nat.mul_le_mul_left L hd)
  constructor <;> apply lt_of_le_of_lt _ hb <;> rw [Nat.add_mul,one_mul] <;> omega

theorem list_bound {b : ℕ} {l : List ℚ} (h : ∀ q ∈ l, InputBits b q) :
    (ratListEnc l).length ≤ l.length * (2*(3*b+3)+1) := by
  have hs : (l.map fun q => (encRat q).length).sum ≤ l.length*(3*b+3) := by
    have hh := List.sum_le_length_nsmul (l.map fun q => (encRat q).length) (3*b+3)
      (fun x hx => by
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
        exact RuntimeGrowthTape.rat_bits_length (h q hq))
    simpa using hh
  rw [ratListEnc,Cslib.Encoding.length_encList]
  nlinarith only [hs]

open Finset Model
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (R : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "a₀" => RuntimeDirection.pack g v k T D R l w
local notation "U₀" => R.toFinset

theorem edges_pack : edges a₀ = Fintype.card E := by
  simp [edges,RuntimeDirection.pack,Fintype.card_congr k]
theorem rows_pack (hr : R.Nodup) : rows a₀ = R.toFinset.card := by
  simp [rows,RuntimeDirection.pack,List.toFinset_card_of_nodup hr]
theorem square_pack (hr : R.Nodup) : square a₀ = M U₀ E := by
  rw [square,edges_pack,rows_pack g v k T D R l w hr,M]
theorem rounds_pack (hr : R.Nodup) : rounds a₀ = N U₀ E := by
  rw [rounds,square_pack g v k T D R l w hr,rows_pack g v k T D R l w hr,N]
theorem start_pack (hr : R.Nodup) : start a₀ = power U₀ E w := by
  rw [start,edges_pack]
  change exponent (_ * (R.map w).sum) = _
  rw [RuntimeDirection.sum_regions R w hr]
  rfl

theorem cap_pack (hr : R.Nodup) (hU : 0 < R.toFinset.card)
    (hw : ∀ C ∈ U₀, 0 ≤ w C)
    (p : Finset V → ℚ) (J : Finset E)
    (hp : ∀ C ∈ U₀, 0 ≤ p C ∧ p C ≤ w C)
    (hg : ∀ C ∈ U₀, Grid (2*M U₀ E) (p C)) :
    (cellEnc (R.map p, mask k J)).length ≤ cap a₀ := by
  have hD : 0 < 2*M U₀ E := Nat.mul_pos (by decide) (M_pos hU)
  have hbits : ∀ x ∈ R.map p, InputBits (width a₀) x := by
    intro x hx
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hx
    have h : C ∈ U₀ := List.mem_toFinset.mpr hC
    rw [width,square_pack g v k T D R l w hr]
    change InputBits ((ceilNat (R.map w).sum + 1) * (2*M U₀ E)).size _
    rw [RuntimeDirection.sum_regions R w hr]
    apply grid_bits hD (hg C h) (hp C h).1
    refine (hp C h).2.trans ((Finset.single_le_sum hw h).trans ?_)
    exact (Int.le_ceil _).trans (by
      unfold ceilNat
      rw [← Int.cast_natCast]
      exact Int.cast_le.mpr (Int.self_le_toNat _))
  have hs := list_bound hbits
  rw [List.length_map] at hs
  rw [cellEnc,length_encProd]
  simp only [RuntimeGrowthTape.mask_length_enc,mask_length,cap,rows,edges,RuntimeDirection.pack,
    List.length_map,netPack_length] at hs ⊢
  omega

end PCTSP.RuntimeProjected
