module

public import PCTSP.GrowthBits
public import PCTSP.TwinRound

@[expose] public section

/-!
Quantitative exact-arithmetic certificates for the entire interpolation
phase, rather than merely the single-step denominator recurrence.
No computational complexity is asserted for the join oracle itself.
-/
namespace PCTSP.Interpolation
open Finset Model Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {T : Finset V} {U : Finset (Finset V)} {J : Finset E}
    {l z : E → ℚ} {w : Finset V → ℚ}

/-- At each transition we record the next actual vector and its common denominator.
The list excludes the initial state, so its length is the number of interior transitions. -/
inductive GridTrace (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) : (E → ℚ) → ℕ → List ((E → ℚ) × ℕ) → Finset E → Prop
  | finish {z : E → ℚ} {H : Finset (Finset V)} {J : Finset E} {D : ℕ} (dir : direction g T l U H w z J)
      (paid : score g l U w J ≤ energy g l U w z)
      (hz : admissible g T z) (pos : 0 < D) (grid : ∀ e, Grid D (z e)) :
      GridTrace g T l U w z D [] J
  | step {z : E → ℚ} {H : Finset (Finset V)} {J : Finset E} {t : ℚ} {D B : ℕ} {xs : List ((E → ℚ) × ℕ)} {G : Finset E} (dir : direction g T l U H w z J)
      (time : 0 < t ∧ t < 1)
      (active : ∃ C ∈ H, mass (ind J) (g.cut C) < 2 ∧ mass (mix z (ind J) t) (g.cut C) = 2)
      (progress : low g U z ⊂ low g U (mix z (ind J) t))
      (paid : energy g l U w (mix z (ind J) t) ≤ energy g l U w z)
      (hz : admissible g T z) (pos : 0 < D) (grid : ∀ e, Grid D (z e))
      (denBound : B ≤ Fintype.card E * D)
      (rest : GridTrace g T l U w (mix z (ind J) t) B xs G) :
      GridTrace g T l U w z D ((mix z (ind J) t,B)::xs) G

theorem Execution.grid_trace {n D : ℕ} (h : Execution g T l U w z n J)
    (hz : admissible g T z) (hd : 0 < D) (hg : ∀ e, Grid D (z e)) :
    ∃ xs, GridTrace g T l U w z D xs J ∧ xs.length+1 = n := by
  induction h generalizing D with
  | finish dir paid => exact ⟨[],.finish dir paid hz hd hg,rfl⟩
  | step dir time active feas progress paid rest ih =>
    obtain ⟨C,hC,hlo,he⟩ := active
    obtain ⟨B,hB,hb,hgrid⟩ := denominator hd hz hg (dir.2.2.1 C hC) hlo he
    obtain ⟨xs,hxs,hlen⟩ := ih feas hB hgrid
    exact ⟨_,.step dir time ⟨C,hC,hlo,he⟩ progress paid hz hd hg hb hxs,by simp [hlen]⟩

/-- All visited states, including the first one, have denominator at
most D times one factor of 2^k per interior iteration. -/
theorem GridTrace.bounds {D k : ℕ} {xs : List ((E → ℚ) × ℕ)}
    (tr : GridTrace g T l U w z D xs J) (hk : Fintype.card E ≤ 2^k) :
    ∀ q ∈ (z,D)::xs,
      0 < q.2 ∧ q.2 ≤ D*(2^k)^xs.length ∧
        admissible g T q.1 ∧ ∀ e, Grid q.2 (q.1 e) := by
  induction tr with
  | @finish z H J D dir paid hz pos grid =>
    intro q hq
    have eq : q = (z,D) := by simpa using hq
    subst q
    exact ⟨pos,by simp,hz,grid⟩
  | @step z H J t D B xs G dir time active progress paid hz pos grid denBound rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with hq|hq
    · subst q
      exact ⟨pos, Nat.le_mul_of_pos_right D (by positivity),hz,grid⟩
    · obtain ⟨hpos,hb,hz',hg'⟩ := ih q hq
      refine ⟨hpos,hb.trans ?_,hz',hg'⟩
      calc
        B * (2^k)^xs.length ≤ ((2^k)*D) * (2^k)^xs.length :=
          Nat.mul_le_mul_right _ (denBound.trans (Nat.mul_le_mul_right D hk))
        _ = D * (2^k)^((mix z (ind J) t,B)::xs).length := by simp [pow_succ]; ring

/-- A nonnegative number at most one with common denominator D admits
a representation whose two integers both have at most b+1 bits. -/
theorem grid_fits {D b : ℕ} {x : ℚ} (hd : 0 < D) (hb : D ≤ 2^b)
    (hx : 0 ≤ x ∧ x ≤ 1) (hg : Grid D x) :
    Fits (b+1) x := by
  obtain ⟨i,hi,hle,he⟩ := hg.encode hx.1 (show x ≤ (1 : ℕ) by simpa using hx.2)
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have ha : a ≤ D := by
    have hh : a ≤ 1*D := by exact_mod_cast hle
    simpa using hh
  have hlt : D < 2^(b+1) := hb.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  refine ⟨a,D,ha.trans_lt hlt,hd,hlt,?_⟩
  rw [eq_div_iff (by exact_mod_cast hd.ne' : (D : ℚ) ≠ 0)]
  simpa only [Int.cast_natCast] using he

/-- Whole execution bit bound in terms of an initial common denominator
and any logarithmic edge bound k, i.e. |E| ≤ 2^k. -/
theorem Execution.bit_trace {n D b k : ℕ} (h : Execution g T l U w z n J)
    (hz : admissible g T z) (hd : 0 < D) (hden : D ≤ 2^b)
    (hg : ∀ e, Grid D (z e)) (hk : Fintype.card E ≤ 2^k) :
    ∃ xs, GridTrace g T l U w z D xs J ∧ xs.length+1 = n ∧
      ∀ q ∈ (z,D)::xs,
        ∀ e, Fits (b+k*U.card+1) (q.1 e) := by
  obtain ⟨xs,tr,hsize⟩ := h.grid_trace hz hd hg
  refine ⟨xs,tr,hsize,?_⟩
  have hc : xs.length ≤ U.card := by have := h.guarantee.2.2; omega
  intro q hq e
  obtain ⟨hpos,hb,ha,hgrid⟩ := tr.bounds hk q hq
  have hu : q.2 ≤ 2^(b+k*U.card) := by
    calc
      q.2 ≤ D * (2^k)^xs.length := hb
      _ ≤ 2^b * (2^k)^xs.length := Nat.mul_le_mul_right _ hden
      _ = 2^(b+k*xs.length) := by rw [pow_add,pow_mul]
      _ ≤ 2^(b+k*U.card) := Nat.pow_le_pow_right (by decide) (by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left k hc) b)
  exact grid_fits hpos hu (ha.1 e) (hgrid e)

section Input
variable [Fintype V]

/-- End-to-end bound starting with rational input entries of at most b bits,
including clipping before the loop. The per-coordinate explicit bit bound
is b·|E| + k·|U| + 1; take any k with |E| ≤ 2^k. -/
theorem rounding_bit_trace {b k : ℕ}
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (hz : EJ.Feas g T z) (hinput : ∀ e, InputBits b (z e))
    (hk : Fintype.card E ≤ 2^k) :
    ∃ n J D xs, 0 < D ∧ GridTrace g T l U w (TwinStep.clip z) D xs J ∧
      xs.length + 1 = n ∧ n ≤ U.card+1 ∧ Join g T J ∧
      score g l U w J ≤ energy g l U w z ∧
      ∀ q ∈ (TwinStep.clip z,D)::xs, ∀ e,
        Fits (b*Fintype.card E+k*U.card+1) (q.1 e) := by
  obtain ⟨D,hD,hbound,hgrid⟩ := commonDen z hinput
  have hc : ∀ e, Grid D (TwinStep.clip z e) := by
    intro e
    unfold TwinStep.clip
    by_cases h : z e ≤ 1
    · simpa only [min_eq_left h] using hgrid e
    · rw [min_eq_right (not_le.mp h).le]
      exact ⟨D,by simp⟩
  obtain ⟨n,J,ex,hjoin,hcost,hn⟩ := TwinStep.rounding lam ht hf hl hw hz
  obtain ⟨xs,tr,hsize,hfits⟩ :=
    ex.bit_trace (TwinStep.clip_admissible hz) hD hbound hc hk
  exact ⟨n,J,D,xs,hD,tr,hsize,hn,hjoin,hcost,hfits⟩

end Input
end PCTSP.Interpolation
