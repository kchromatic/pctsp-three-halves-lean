module

public import PCTSP.RuntimeGrowthTapeDefsV9

@[expose] public section

/-! Actual encoding-length bounds for all correctly shaped sparse growth
states. The polynomial guard is never active on such states with the
mathematically certified per-coordinate bit width. -/
namespace PCTSP.RuntimeGrowthTape
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Growth
set_option maxHeartbeats 500000

private theorem tape_list_bound {A : Type} (enc : A ↪ List Bool) {l : List A} {n b : ℕ}
    (hlen : l.length ≤ n) (helem : ∀ a ∈ l, (enc a).length ≤ b) :
    (encList enc l).length ≤ n*(2*b+1) := by
  have hs : (l.map fun a => (enc a).length).sum ≤ l.length*b := by
    exact (by
      have hh := List.sum_le_length_nsmul (l.map fun a => (enc a).length) b
        (fun x hx => by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx; exact helem a ha)
      simpa using hh)
  rw [Cslib.Encoding.length_encList]
  have h := Nat.mul_le_mul_right (2*b+1) hlen
  nlinarith only [hs,h]

def rawWidth (p : Input) (b : ℕ) : ℕ :=
  4*n p+1+b+b*(m p+n p)

theorem input_dimensions (p : Input) :
    4*n p+4*m p+8 ≤ (inputEnc p).length+1 := by
  have he := Cslib.Encoding.length_le_length_encList edgeEnc p.1.1.1.2
  obtain ⟨⟨⟨⟨nv,es⟩,base⟩,flag⟩,cs,ps⟩ := p
  cases flag <;>
    simp only [n,m,inputEnc,netEnc,length_encProd,encUnary_apply,List.length_replicate] at *
  all_goals omega

theorem rat_bits_length {b : ℕ} {q : ℚ} (h : InputBits b q) :
    (encRat q).length ≤ 3*b+3 := by
  have h1 := Nat.size_le.mpr h.1
  have h2 := Nat.size_le.mpr h.2
  rw [length_encRat]
  omega

theorem raw_input_bits (p : Input) (q : ℚ)
    (hq : q ∈ p.2.1 ∨ q ∈ p.2.2) : InputBits (inputEnc p).length q := by
  have he (l : List ℚ) (h : q ∈ l) : (encRat q).length ≤ (encList encRat l).length := by
    rw [Cslib.Encoding.length_encList]
    have hs := List.single_le_sum (M := ℕ) (l := l.map fun q => (encRat q).length)
      (fun _ _ => Nat.zero_le _) ((encRat q).length) (List.mem_map.mpr ⟨_,h,rfl⟩)
    omega
  have hb : (encRat q).length ≤ (inputEnc p).length := by
    simp only [inputEnc,length_encProd]
    rcases hq with h|h
    · have hh := he _ h
      omega
    · have hh := he _ h
      omega
  have hp := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hb
  exact ⟨(natAbs_num_lt_two_pow_length_encRat q).trans_le hp,
    (den_lt_two_pow_length_encRat q).trans_le hp⟩

theorem mask_length_enc (a : Mask) : (maskEnc a).length = 3*a.length := by
  simp [maskEnc,Cslib.Encoding.length_encList,Nat.mul_comm]
  omega

theorem row_length_bound (r : Row) (nv w : ℕ)
    (hr : (region r).length = nv) (hp : (payment r).length = nv)
    (he : InputBits w (elapsed r)) (hg : InputBits w (grow r))
    (hpay : ∀ q ∈ payment r, InputBits w q) :
    (rowEnc r).length ≤ 13*nv+7+(2*nv+4)*(3*w+3) := by
  have he' := rat_bits_length he
  have hg' := rat_bits_length hg
  have hps := tape_list_bound encRat (n := nv) (b := 3*w+3) hp.le
    (fun q hq => rat_bits_length (hpay q hq))
  have hmask : (maskEnc r.1.1).length = 3*nv := by rw [mask_length_enc]; exact congrArg (3*·) hr
  have hbool : (encBool r.1.2).length = 1 := by cases r.1.2 <;> rfl
  change (encRat r.2.1).length ≤ _ at he'
  change (encRat r.2.2.1).length ≤ _ at hg'
  change (encList encRat r.2.2.2).length ≤ _ at hps
  simp only [rowEnc,length_encProd,hmask,hbool]
  nlinarith only [he',hg',hps]

theorem merge_length_bound (r : Merge) (nv ne : ℕ)
    (h₁ : r.1.1.length = nv) (h₂ : r.1.2.length = nv) (he : r.2 < ne) :
    (mergeEnc r).length ≤ 18*nv+3+ne := by
  simp only [mergeEnc,length_encProd,mask_length_enc,h₁,h₂,encUnary_apply,List.length_replicate]
  omega

/-- Certificate sufficient to disable the actual encoded-length guard.
The shape bounds count the actual materialized rows, not subsets of V. -/
theorem state_size_bound (p : Input) (s : State) (b : ℕ)
    (hb : b ≤ (inputEnc p).length)
    (hrows : (rows s).length ≤ 2*n p+1)
    (hlog : (log s).length ≤ 2*n p+1)
    (hrow : ∀ r ∈ rows s, (region r).length = n p ∧ (payment r).length = n p ∧
      InputBits (rawWidth p b) (elapsed r) ∧ InputBits (rawWidth p b) (grow r) ∧
      ∀ q ∈ payment r, InputBits (rawWidth p b) q)
    (hmerge : ∀ r ∈ log s, r.1.1.length = n p ∧ r.1.2.length = n p ∧ r.2 < m p) :
    (stateEnc s).length ≤ cap p := by
  let k := (inputEnc p).length+1
  have hd : 4*n p+4*m p+8 ≤ k := input_dimensions p
  have hk : 8 ≤ k := by omega
  have hb' : b ≤ k := hb.trans (Nat.le_succ _)
  have hnm : m p+n p ≤ k := by omega
  have hprod : b*(m p+n p) ≤ k*k := Nat.mul_le_mul hb' hnm
  have hh : rawWidth p b ≤ 2*k*k := by
    have hkk : 2*k ≤ k*k := by
      exact Nat.mul_le_mul_right k (by omega)
    unfold rawWidth
    nlinarith only [hd,hb',hprod,hkk,Nat.zero_le (m p)]
  have hrat : 3*rawWidth p b+3 ≤ 7*k*k := by
    have hkk : 3 ≤ k*k := by
      exact (show 3 ≤ k by omega).trans (by simpa using Nat.mul_le_mul_left k (show 1 ≤ k by omega))
    nlinarith only [hh,hkk]
  have hrw (r : Row) (hr : r ∈ rows s) : (rowEnc r).length ≤ 8*k*k*k := by
    obtain ⟨ha,hp,he,hg,hs⟩ := hrow r hr
    have hlen := row_length_bound r (n p) (rawWidth p b) ha hp he hg hs
    have hmul := Nat.mul_le_mul (show 2*n p+4 ≤ k by omega) hrat
    have hrem : 13*n p+7 ≤ k*k*k := by
      have h1 : 13*n p+7 ≤ 4*k := by omega
      have h2 : 4 ≤ k*k := by
        exact (show 4 ≤ k by omega).trans (by simpa using Nat.mul_le_mul_left k (show 1 ≤ k by omega))
      exact h1.trans (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left k h2)
    nlinarith only [hlen,hmul,hrem]
  have hlg (r : Merge) (hr : r ∈ log s) : (mergeEnc r).length ≤ 6*k := by
    obtain ⟨h₁,h₂,h₃⟩ := hmerge r hr
    have hlen := merge_length_bound r (n p) (m p) h₁ h₂ h₃
    omega
  have hrl := tape_list_bound rowEnc (n := k) (b := 8*k*k*k)
    (hrows.trans (by omega)) hrw
  have hll := tape_list_bound mergeEnc (n := k) (b := 6*k)
    (hlog.trans (by omega)) hlg
  have hbool : (encBool s.2).length = 1 := by cases s.2 <;> rfl
  change (encList rowEnc s.1.1).length ≤ _ at hrl
  change (encList mergeEnc s.1.2).length ≤ _ at hll
  have hs : (stateEnc s).length ≤ 64*k*k*k*k+24*k*k+6*k+4 := by
    simp only [stateEnc,length_encProd,hbool]
    nlinarith only [hrl,hll]
  have hk1 : k ≤ k*k := by simpa using Nat.mul_le_mul_left k (show 1 ≤ k by omega)
  have hk2 : k*k ≤ k*k*k*k := by
    have h := Nat.mul_le_mul hk1 hk1
    nlinarith only [h]
  have hk3 : k*k*k*k ≤ k*k*k*k*k := by
    simpa using Nat.mul_le_mul_left (k*k*k*k) (show 1 ≤ k by omega)
  have hk4 : 4 ≤ 4*k*k*k*k*k := by
    have := (show 1 ≤ k by omega).trans (hk1.trans (hk2.trans hk3))
    nlinarith only [this]
  unfold cap
  change (stateEnc s).length ≤ 100*k*k*k*k*k + _
  nlinarith only [hs,hk1,hk2,hk3,hk4,Nat.zero_le (stateEnc (initial p)).length]

#print axioms state_size_bound
end PCTSP.RuntimeGrowthTape
