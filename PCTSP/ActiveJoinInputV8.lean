module

public import PCTSP.ActiveJoinV8
public import PCTSP.GrowthBits
public import PCTSP.TwinRound

@[expose] public section

/-! Explicit clipped rational input, homogeneous scaling and a
polynomial bit-width/fuel bound for all states of the active-face walk. -/
namespace PCTSP.ActiveJoin
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Graph V E} {T : Finset V}

def scale (z : E → ℚ) : ℕ := ∏ e, (z e).den

def start (z : E → ℚ) : Point E :=
  let p := TwinStep.clip z
  let D := scale p
  (D,fun e => (p e).num * ((D/(p e).den : ℕ) : ℤ))

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem scale_pos (z : E → ℚ) : 0 < scale z :=
  prod_pos fun e _ => (z e).den_pos

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem scale_dvd (z : E → ℚ) (e : E) : (z e).den ∣ scale z :=
  dvd_prod_of_mem (fun e => (z e).den) (mem_univ e)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem start_pos (z : E → ℚ) : 0 < (start z).1 := by
  change 0 < (scale (TwinStep.clip z) : ℤ)
  exact_mod_cast scale_pos (TwinStep.clip z)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem start_norm (z : E → ℚ) : normalized (start z) = TwinStep.clip z := by
  funext e
  let p := TwinStep.clip z
  let d := scale p
  have hd : 0 < d := scale_pos p
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hden : ((p e).den : ℚ) ≠ 0 := by exact_mod_cast (p e).den_ne_zero
  have he : (d / (p e).den)* (p e).den = d := Nat.div_mul_cancel (scale_dvd p e)
  have he' : ((d / (p e).den : ℕ) : ℚ) * ((p e).den : ℚ) = (d : ℚ) := by
    exact_mod_cast he
  change (((p e).num * ((d/(p e).den : ℕ) : ℤ) : ℤ) : ℚ)/(d : ℚ) = p e
  calc
    _ = ((p e).num : ℚ)/((p e).den : ℚ) := by
      rw [Int.cast_mul,Int.cast_natCast]
      apply (div_eq_div_iff hdq hden).mpr
      rw [mul_assoc,he']
    _ = p e := (p e).num_div_den

omit [Fintype V] [DecidableEq E] in
theorem valid_of_normalized {x : Point E} (hd : 0 < x.1)
    (hx : Interpolation.admissible g T (normalized x)) : Valid g T x := by
  intro r
  have he : 0 ≤ reval g (normalized x) r := by
    cases r with
    | lower e => exact (hx.1 e).1
    | upper e => exact sub_nonneg.mpr (hx.1 e).2
    | cut S hs => exact sub_nonneg.mpr (hx.2 S hs)
  have hh := mul_nonneg (show (0:ℚ) ≤ (x.1 : ℚ) by exact_mod_cast hd.le) he
  rw [← eval_normalized x hd r] at hh
  exact_mod_cast hh

omit [Fintype V] [DecidableEq E] in
theorem start_valid {z : E → ℚ} (hz : EJ.Feas g T z) : Valid g T (start z) := by
  apply valid_of_normalized (start_pos z)
  rw [start_norm]
  exact TwinStep.clip_admissible hz

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem start_cost (z c : E → ℚ) (hc : ∀ e, 0 ≤ c e) :
    cost c (normalized (start z)) ≤ cost c z := by
  rw [start_norm]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hc e)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem start_bits {B : ℕ} {z : E → ℚ} (hb : ∀ e, Growth.InputBits B (z e)) :
    (start z).1.toNat ≤ 2^(B*Fintype.card E) := by
  have hden (e : E) : (TwinStep.clip z e).den ≤ 2^B := by
    unfold TwinStep.clip
    rcases le_total (z e) 1 with h|h
    · rw [min_eq_left h]
      exact (hb e).2.le
    · rw [min_eq_right h]
      exact Nat.one_le_pow _ _ (by decide)
  have hle : scale (TwinStep.clip z) ≤ ∏ _ : E, (2:ℕ)^B :=
    prod_le_prod (fun e _ => hden e)
  change (Int.ofNat (scale (TwinStep.clip z))).toNat ≤ _
  simpa [prod_const,pow_mul] using hle

/-- B is a width for the initial scale; W bounds the supplied kernel's
integer row-loss range. The bisection fuel is a width, not a magnitude. -/
def fuel (q B W : ℕ) : ℕ := B+(q+2)*W+1

theorem sufficient_fuel (D M q B W : ℕ) (hD : D ≤ 2^B) (hM : M ≤ 2^W) :
    M^(q+2)*D+1 ≤ 2^(fuel q B W) := by
  have h1 : M^(q+2)*D ≤ 2^(B+(q+2)*W) := by
    calc
      _ ≤ (2^W)^(q+2)*2^B := Nat.mul_le_mul (Nat.pow_le_pow_left hM _) hD
      _ = 2^(B+(q+2)*W) := by rw [← pow_mul,← pow_add]; congr 1; ring
  unfold fuel
  rw [pow_succ (2:ℕ) (B+(q+2)*W)]
  have hpos : 0 < (2:ℕ)^(B+(q+2)*W) := by positivity
  omega

/- For every actual visited state the numerator and common denominator
have binary width at most the initial scale width plus q kernel widths. -/
omit [Fintype V] [DecidableEq E] in
theorem visit_bits {M f q B W : ℕ} {c : E → ℚ} {rs : List (Row T E)}
    {x : Point E} {a : Walk T E}
    (h : WalkGood g M f q c rs x a) (hD : x.1.toNat ≤ 2^B)
    (hM : M ≤ 2^W) {y : Point E} (hy : y ∈ a.visits) :
    y.1.natAbs ≤ 2^(B+q*W) ∧ ∀ e, (y.2 e).natAbs ≤ 2^(B+q*W) := by
  obtain ⟨hv,hy',hb⟩ := h.visits_bound _ hy
  have hh : y.1.toNat ≤ M^q*x.1.toNat := by
    rw [Int.toNat_le,Int.natCast_mul,Int.natCast_pow]
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Int.self_le_toNat _
  have hbound : M^q*x.1.toNat ≤ 2^(B+q*W) := by
    calc
      _ ≤ (2^W)^q*2^B := Nat.mul_le_mul (Nat.pow_le_pow_left hM _) hD
      _ = 2^(B+q*W) := by rw [← pow_mul,← pow_add]; congr 1; ring
  have hd : y.1.natAbs ≤ 2^(B+q*W) := by
    have h := hh.trans hbound
    omega
  refine ⟨hd,fun e => ?_⟩
  have he := valid_box hv e
  have hle : (y.2 e).natAbs ≤ y.1.natAbs := by
    omega
  exact hle.trans hd

/- Polynomial bit-size bound for every query on a ray, including
infeasible probes with negative edge coordinates. -/
omit [Fintype V] [DecidableEq E] in
theorem probe_bits {M W f k : ℕ} {rs : List (Row T E)} {x : Point E} {v : E → ℤ}
    (hv : Direction g M rs v) (hx : Valid g T x) (hd : 0 < x.1)
    (hM : M ≤ 2^W) (hD : x.1.natAbs ≤ 2^f) (hk : k ≤ 2^f) :
    let y := probe M k x v
    y.1.natAbs ≤ 2^(f+2*W+1) ∧ ∀ e, (y.2 e).natAbs ≤ 2^(f+2*W+1) := by
  have hMd : M^2 ≤ 2^(2*W) := by
    calc
      _ ≤ (2^W)^2 := Nat.pow_le_pow_left hM _
      _ = 2^(2*W) := by rw [← pow_mul,Nat.mul_comm]
  have hMd' : M^2*x.1.natAbs ≤ 2^(f+2*W) := by
    calc
      _ ≤ 2^(2*W)*2^f := Nat.mul_le_mul hMd hD
      _ = _ := by rw [← pow_add,Nat.add_comm]
  have hkm : k*M ≤ 2^(f+2*W) := by
    calc
      _ ≤ 2^f*2^W := Nat.mul_le_mul hk hM
      _ ≤ 2^(f+2*W) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have he (e : E) : (v e).natAbs ≤ M := by
    have hh := hv.bound (.lower e)
    simp only [eval] at hh
    omega
  refine ⟨?_,fun e => ?_⟩
  · simp [probe,next,Int.natAbs_mul,Int.natAbs_pow]
    exact hMd'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · have hb := valid_box hx e
    have hm : (x.2 e).natAbs ≤ x.1.natAbs := by
      omega
    change ((((M : ℤ)^2)*x.2 e - (k : ℤ)*v e)).natAbs ≤ _
    have hsub := Int.natAbs_sub_le (((M : ℤ)^2)*x.2 e) ((k : ℤ)*v e)
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hsub
    have h1 := (Nat.mul_le_mul_left (M^2) hm).trans hMd'
    have h2 := (Nat.mul_le_mul_left k (he e)).trans hkm
    apply hsub.trans
    rw [pow_succ (2:ℕ) (f+2*W)]
    omega

/-- Main rational-input wrapper: the caller supplies two certified primitives,
a row-direction width W, and an upper bound B on input rational bit size. -/
def run (g : Graph V E) (sep : Point E → Option (Row T E))
    (kernel : List (Row T E) → E → ℤ) (c z : E → ℚ) (M B W : ℕ)
    (order : List E) : Option (Solution T E) :=
  solve g sep kernel c M (fuel (Fintype.card E) (B*Fintype.card E) W) order (start z)

theorem run_spec {sep : Point E → Option (Row T E)} {kernel : List (Row T E) → E → ℤ}
    (hs : Sep g T sep) {M B W : ℕ} (hM : 0 < M) (hMW : M ≤ 2^W)
    (hk : Kernel g T M kernel) {c z : E → ℚ} (hc : ∀ e, 0 ≤ c e)
    (hz : EJ.Feas g T z) (hb : ∀ e, Growth.InputBits B (z e))
    (order : List E) (hn : order.Nodup) (he : ∀ e, e ∈ order) :
    ∃ a, run g sep kernel c z M B W order = some a ∧
      Join g T a.join ∧ cost c (ind a.join) ≤ cost c z ∧
      a.history.visits.length = Fintype.card E+1 ∧
      a.history.calls+a.pruneCalls ≤ Fintype.card E*(fuel (Fintype.card E)
        (B*Fintype.card E) W+2) ∧
      ∀ y ∈ a.history.visits,
      y.1.natAbs ≤ 2^(B*Fintype.card E+Fintype.card E*W) ∧
        ∀ e, (y.2 e).natAbs ≤ 2^(B*Fintype.card E+Fintype.card E*W) := by
  obtain ⟨a,ha,ha',hj,hcost,hcnt⟩ := solve_spec hs hM hk hc (start_valid hz)
    (start_pos z) order hn he (sufficient_fuel _ _ _ _ _ (start_bits hb) hMW)
  exact ⟨a,ha,hj,hcost.trans (start_cost z c hc),ha'.visit_length,hcnt,
    fun y hy => visit_bits ha' (start_bits hb) hMW hy⟩

end PCTSP.ActiveJoin

#print axioms PCTSP.ActiveJoin.run_spec
