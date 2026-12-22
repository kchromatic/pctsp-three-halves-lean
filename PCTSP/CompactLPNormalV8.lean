module

public import PCTSP.CompactLPMatrixV8

@[expose] public section

/-!
Interface to the signed normalized homogeneous solver
`WTAP.Frontier.Hom.answer` (Lean 4.37). The mathematical counterpart of
its success specification is expressed over ℚ; the actual WTAP theorem
over ℝ implies this by rational cast. No implementation-time theorem is
claimed for the solver or for the input serialization in Lean 4.19.

The bound and chart construction follow DFS-MAP's Affine.lean. An explicit
small-basic-solution interface is supplied for the verified Frontier
`Matrix.exists_int_nonneg_mulVec_eq` theorem. Unlike bare homogenization,
the chart equation prevents zero homogenizer solutions.
-/
namespace PCTSP.CompactLPSolverV8
open Finset
variable {K L : Type} [Fintype L]

/-- Same normalization convention as WTAP Frontier Hom.Normal, over ℚ. -/
def Normal {X Y : Type} [Fintype X] (M : X → Y → ℤ) (q : X → ℚ) : Prop :=
  (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧ ∀ i, ∑ j, (M j i : ℚ) * q j = 0

def chartMatrix (A : K → L → ℤ) (b : K → ℤ) (N : ℕ) :
    Option (Option L) → Option K → ℤ
  | none, none => -(N:ℤ)
  | some _, none => 1
  | none, some i => -b i
  | some none, some _ => 0
  | some (some j), some i => A i j

def decode (q : Option (Option L) → ℚ) (j : L) : ℚ := q (some (some j)) / q none

/-- All feasible normalized vectors have positive scale and decode into
valid affine solutions. This implication does not need any small-solution
bound. -/
theorem chart_decode {A : K → L → ℤ} {b : K → ℤ} {N : ℕ}
    {q : Option (Option L) → ℚ} (h : Normal (chartMatrix A b N) q) :
    0 < q none ∧ IntValid A b (decode q) := by
  obtain ⟨hn,hs,he⟩ := h
  have hh := he none
  simp only [Fintype.sum_option,chartMatrix,Int.cast_neg,Int.cast_natCast,Int.cast_one,one_mul] at hs hh
  have hpos : 0 < q none := by
    by_contra hno
    have hz : q none = 0 := le_antisymm (le_of_not_gt hno) (hn _)
    rw [hz,mul_zero] at hh
    rw [hz] at hs
    linarith
  refine ⟨hpos,fun j => div_nonneg (hn _) hpos.le,fun i => ?_⟩
  have hh := he (some i)
  simp only [Fintype.sum_option,chartMatrix,Int.cast_neg,Int.cast_zero,zero_mul,zero_add] at hh
  simp only [decode,← mul_div_assoc,← sum_div]
  apply (div_eq_iff hpos.ne').mpr
  linarith

/-- Every affine solution inside the coordinate-sum cap gives a
normalized homogeneous witness. No t=0 solution is introduced. -/
theorem chart_encode {A : K → L → ℤ} {b : K → ℤ} {N : ℕ} {z : L → ℚ}
    (h : IntValid A b z) (hb : ∑ j, z j ≤ (N:ℚ)) :
    ∃ q, Normal (chartMatrix A b N) q := by
  let t : ℚ := ((N:ℚ)+1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let q : Option (Option L) → ℚ
    | none => t
    | some none => ((N:ℚ) - ∑ j, z j) * t
    | some (some j) => z j * t
  refine ⟨q,?_,?_,?_⟩
  · rintro (_|(_|j))
    · exact ht.le
    · exact mul_nonneg (sub_nonneg.mpr hb) ht.le
    · exact mul_nonneg (h.1 _) ht.le
  · simp only [Fintype.sum_option,q,← sum_mul]
    have he : ((N:ℚ)+1)*t = 1 := mul_inv_cancel₀ (by positivity)
    linarith
  · rintro (_|i)
    · simp only [Fintype.sum_option,chartMatrix,q,Int.cast_neg,Int.cast_natCast,Int.cast_one,
        one_mul,← sum_mul]
      ring
    · simp only [Fintype.sum_option,chartMatrix,q,Int.cast_neg,Int.cast_zero,
        zero_mul,zero_add,← mul_assoc,← sum_mul,h.2 i]
      ring

/-- Explicit numerical bound on the sum of a small basic solution.
Matches the DFS-MAP Affine.bound at the MAP pinned Frontier theorem. -/
def chartBound [Fintype K] (B : ℕ) : ℕ :=
  Fintype.card L * ((Fintype.card L).factorial *
    (Fintype.card K * B^2 + 1)^Fintype.card L)

/-- Precisely the needed instance of the verified Frontier basic-solution
theorem, expressed over rational coordinates and avoiding any appeal to
runtime of FM. Its input is a signed integer affine equality system with
nonnegative variables. The general Frontier theorem supplies bounded
nonnegative integer p and positive common denominator d. -/
def SmallBasic [Fintype K] (A : K → L → ℤ) (b : K → ℤ) (B : ℕ) : Prop :=
  (∀ i j, (A i j).natAbs ≤ B) → (∀ i, (b i).natAbs ≤ B) →
    (∃ z, IntValid A b z) →
    ∃ d : ℤ, ∃ p : L → ℤ, 0 < d ∧ (∀ j, 0 ≤ p j) ∧
      (∀ i, ∑ j, A i j * p j = d * b i) ∧
      (∀ j, p j ≤ ((Fintype.card L).factorial *
        (Fintype.card K * B^2 + 1)^Fintype.card L : ℕ))

/-- The positive scale chart is feasible whenever the affine system is
feasible and its small basic solution theorem is supplied. -/
theorem chart_exists [Fintype K] {A : K → L → ℤ} {b : K → ℤ} {B : ℕ}
    (small : SmallBasic A b B)
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (h : ∃ z, IntValid A b z) :
    ∃ q, Normal (chartMatrix A b (chartBound (K:=K) (L:=L) B)) q := by
  obtain ⟨d,p,hd,hp,hAp,hbound⟩ := small hA hb h
  have hdq : 0 < (d:ℚ) := by exact_mod_cast hd
  let z : L → ℚ := fun j => (p j : ℚ) / d
  have hz : IntValid A b z := by
    refine ⟨fun j => div_nonneg (by exact_mod_cast hp j) hdq.le,fun i => ?_⟩
    simp only [z,← mul_div_assoc,← sum_div]
    apply (div_eq_iff hdq.ne').mpr
    have hh := hAp i
    exact_mod_cast (show ∑ j, A i j * p j = b i * d by rw [hh,mul_comm])
  apply chart_encode hz
  have hd1 : (1:ℚ) ≤ d := by exact_mod_cast (show (1:ℤ) ≤ d by omega)
  calc
    ∑ j, z j ≤ ∑ j, (p j : ℚ) := by
      apply sum_le_sum
      intro j _
      exact (div_le_iff₀ hdq).mpr (le_mul_of_one_le_right (by exact_mod_cast hp j) hd1)
    _ ≤ ∑ _j : L, (((Fintype.card L).factorial * (Fintype.card K * B^2 + 1)^Fintype.card L : ℕ) : ℚ) := by
      apply sum_le_sum
      intro j _
      exact_mod_cast hbound j
    _ = _ := by simp [chartBound]

/-- Chart bound has a polynomial bit exponent in the numbers of
affine equations/variables and the input bit exponent k. -/
theorem chart_bound_bits [Fintype K] (B k : ℕ) (hB : B ≤ 2^k) :
    chartBound (K:=K) (L:=L) B ≤
      2^(Fintype.card L + Fintype.card L^2 +
        (Fintype.card K + 2*k + 1)*Fintype.card L) := by
  let n := Fintype.card L
  let m := Fintype.card K
  have hn : n ≤ 2^n := (Nat.lt_two_pow_self).le
  have hm : m ≤ 2^m := (Nat.lt_two_pow_self).le
  have hf : n.factorial ≤ 2^(n^2) := by
    calc
      n.factorial ≤ n^n := Nat.factorial_le_pow n
      _ ≤ (2^n)^n := Nat.pow_le_pow_left hn _
      _ = _ := by rw [← pow_mul,sq]
  have hC : m * B^2 + 1 ≤ 2^(m+2*k+1) := by
    have he : m * B^2 ≤ 2^(m+2*k) := by
      calc
        _ ≤ 2^m * (2^k)^2 := Nat.mul_le_mul hm (Nat.pow_le_pow_left hB _)
        _ = _ := by rw [pow_add,mul_comm 2 k,pow_mul]
    calc
      _ ≤ 2^(m+2*k)+1 := Nat.add_le_add_right he 1
      _ ≤ _ := by
        rw [pow_succ]
        have hh : 1 ≤ (2:ℕ)^(m+2*k) := Nat.one_le_pow _ _ (by decide)
        omega
  calc
    chartBound (K:=K) (L:=L) B = n * (n.factorial * (m*B^2+1)^n) := rfl
    _ ≤ 2^n * (2^(n^2) * (2^(m+2*k+1))^n) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul hf (Nat.pow_le_pow_left hC _))
    _ = _ := by
      change 2^n * (2^(n^2) * (2^(m+2*k+1))^n) = 2^(n+n^2+(m+2*k+1)*n)
      rw [← pow_mul,← pow_add,← pow_add]; simp [Nat.add_assoc]

omit [Fintype L] in
theorem chart_dimensions [Fintype K] [Fintype L] :
    Fintype.card (Option (Option L)) = Fintype.card L + 2 ∧
    Fintype.card (Option K) = Fintype.card K + 1 := by
  simp

/-- Coefficient magnitude inherits the explicit polynomial chart-bit cap. -/
theorem chart_matrix_bits [Fintype K] {A : K → L → ℤ} {b : K → ℤ}
    (B k : ℕ) (hB : B ≤ 2^k)
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (j : Option (Option L)) (i : Option K) :
    (chartMatrix A b (chartBound (K:=K) (L:=L) B) j i).natAbs ≤
      2^(k + Fintype.card L + Fintype.card L^2 +
        (Fintype.card K + 2*k + 1)*Fintype.card L) := by
  have hb' : (2:ℕ)^k ≤ 2^(k+Fintype.card L+Fintype.card L^2+
      (Fintype.card K+2*k+1)*Fintype.card L) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases j with (_|(_|j)) <;> rcases i with (_|i)
  · simp only [chartMatrix,Int.natAbs_neg,Int.natAbs_natCast]
    apply (chart_bound_bits B k hB).trans
    apply Nat.pow_le_pow_right (by decide)
    omega
  · exact (by simpa [chartMatrix] using ((hb i).trans hB).trans hb')
  · simp [chartMatrix]; exact Nat.one_le_pow _ _ (by decide)
  · simp [chartMatrix]
  · simp [chartMatrix]; exact Nat.one_le_pow _ _ (by decide)
  · exact ((hA i j).trans hB).trans hb'

/-- Exactly WTAP Hom.Data and Hom.encode, without importing 4.37. -/
abbrev HomData := ℕ × List (List ℤ)

def encode {X Y : Type} (cols : List X) (rows : List Y) (M : X → Y → ℤ) : HomData :=
  (cols.length,rows.map fun i => cols.map fun j => M j i)

/-- Rational weakening of the actual Hom.answer_spec (whose negative
branch rules out real solutions too). -/
def HomSolves (answer : HomData → Bool × List ℚ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
      (cols : List X) (rows : List Y) (M : X → Y → ℤ),
    cols.Nodup → (∀ j, j ∈ cols) → rows.Nodup → (∀ i, i ∈ rows) →
    (∃ q, answer (encode cols rows M) = (true,cols.map q) ∧ Normal M q) ∨
      (answer (encode cols rows M) = (false,[]) ∧ ¬ ∃ q, Normal M q)

/-- Solver success with decoded exact affine solution, conditional on the
verified homogeneous solver and small basic solution interface. -/
theorem solve_chart [Fintype K] (answer : HomData → Bool × List ℚ)
    (solver : HomSolves answer) {A : K → L → ℤ} {b : K → ℤ} {B : ℕ}
    (small : SmallBasic A b B)
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (h : ∃ z, IntValid A b z)
    (cols : List (Option (Option L))) (rows : List (Option K))
    (hn : cols.Nodup) (hc : ∀ j, j ∈ cols) (hr : rows.Nodup) (hd : ∀ i, i ∈ rows) :
    let M := chartMatrix A b (chartBound (K:=K) (L:=L) B)
    ∃ q, answer (encode cols rows M) = (true,cols.map q) ∧
      0 < q none ∧ IntValid A b (decode q) := by
  intro M
  rcases solver cols rows M hn hc hr hd with ⟨q,hq,hv⟩ | ⟨_,hno⟩
  · exact ⟨q,hq,chart_decode hv⟩
  · exact False.elim (hno (chart_exists small hA hb h))

end PCTSP.CompactLPSolverV8
