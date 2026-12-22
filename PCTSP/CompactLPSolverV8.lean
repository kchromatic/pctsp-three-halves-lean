module

public import PCTSP.RootFlowMaxV7
public import PCTSP.LPCertificateV6
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
Generic exact finite LP certificate and affine compilation. The nonnegative
combination theorem in LPCertificateV6 supplies dual certificates without a
dependency on a newer LP duality library. This is a feasibility-to-optimum
interface, not a time bound for Fourier–Motzkin elimination.
-/
namespace PCTSP.CompactLPSolverV8
open Finset Eliminate
variable {I J : Type} [Fintype I] [Fintype J]

def dot (a x : J → ℚ) : ℚ := ∑ j, a j * x j

def Feasible (A : I → J → ℚ) (b : I → ℚ) (x : J → ℚ) : Prop :=
  ∀ i, 0 ≤ b i + dot (A i) x

def Certified (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ)
    (x : J → ℚ) (lam : I → ℚ) : Prop :=
  Feasible A b x ∧ (∀ i, 0 ≤ lam i) ∧
  (∀ j, ∑ i, lam i * A i j = c j) ∧
  dot c x + dot lam b = 0

/-- Weak duality and equality of objective values give optimality. -/
theorem certified_optimal {A : I → J → ℚ} {b : I → ℚ} {c : J → ℚ}
    {x : J → ℚ} {lam : I → ℚ} (h : Certified A b c x lam) :
    ∀ p, Feasible A b p → dot c x ≤ dot c p := by
  intro p hp
  have he : (∑ i, lam i * dot (A i) p) = dot c p := by
    unfold dot
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← h.2.2.1 j,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  have hn := sum_nonneg (s := (univ : Finset I))
    (fun i _ => mul_nonneg (h.2.1 i) (hp i))
  simp only [mul_add,sum_add_distrib,he] at hn
  change 0 ≤ dot lam b + dot c p at hn
  linarith [h.2.2.2]

private def epiRows (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ) :
    Option I → Eliminate.Row J
  | none => ⟨fun j => -c j,1,0⟩
  | some i => ⟨A i,0,b i⟩

omit [Fintype I] in
private theorem epi_iff (A : I → J → ℚ) (b : I → ℚ) (c x : J → ℚ) (t : ℚ) :
    (∀ i, 0 ≤ eval univ x t (epiRows A b c i)) ↔ Feasible A b x ∧ dot c x ≤ t := by
  constructor
  · intro h
    refine ⟨fun i => ?_,?_⟩
    · have h' := h (some i)
      simpa [eval,epiRows,dot,add_comm] using h'
    · have h' := h none
      simp only [eval,epiRows,neg_mul,sum_neg_distrib,one_mul,add_zero] at h'
      unfold dot
      linarith
  · intro h
    rintro (_|i)
    · simp [eval,epiRows,neg_mul,sum_neg_distrib]
      exact h.2
    · simpa [eval,epiRows,dot,add_comm] using h.1 i

/-- Exact primal-dual certificates from bounded nonempty rational LPs.
The objective and constraint matrices may contain signed entries. -/
theorem certificate_exists (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ)
    (hf : ∃ x, Feasible A b x)
    (hb : ∃ L, ∀ x, Feasible A b x → L ≤ dot c x) :
    ∃ x lam, Certified A b c x lam := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨L,hL⟩ := hb
  obtain ⟨t,⟨p,hp⟩,hm,row,⟨w,hw,ha,hrb,hrc⟩,hzero,hpos,ht⟩ :=
    labelled_cert (epiRows A b c)
      ⟨dot c x,x,(epi_iff A b c x _).mpr ⟨hx,le_rfl⟩⟩
      ⟨L,fun t ⟨p,hp⟩ => (hL p ((epi_iff A b c p t).mp hp).1).trans
        ((epi_iff A b c p t).mp hp).2⟩
  have hw0 : row.b = w none := by simpa [epiRows,Fintype.sum_option] using hrb
  have hdot : dot c p = t := by
    have hh := (epi_iff A b c p t).mp hp
    exact le_antisymm hh.2 (hm _ ⟨p,(epi_iff A b c p _).mpr ⟨hh.1,le_rfl⟩⟩)
  let lam := fun i : I => w (some i) / row.b
  refine ⟨p,lam, (epi_iff A b c p t).mp hp |>.1,
    fun i => div_nonneg (hw _) hpos.le, ?_, ?_⟩
  · intro j
    have hj := ha j
    rw [hzero] at hj
    simp only [Fintype.sum_option,epiRows,mul_neg,← hw0] at hj
    have hh : (∑ i, w (some i) * A i j) = row.b * c j := by linarith
    simp only [lam,div_mul_eq_mul_div]
    rw [← sum_div,hh]
    field_simp
  · have hh : row.c = ∑ i, w (some i) * b i := by
      simpa [Fintype.sum_option,epiRows] using hrc
    unfold dot
    simp only [lam,div_mul_eq_mul_div,← sum_div,← hh]
    change dot c p + row.c / row.b = 0
    rw [hdot, ht]
    ring

abbrev AffVar (I J : Type) := J ⊕ (I ⊕ I)
abbrev AffRow (I J : Type) := I ⊕ (J ⊕ Unit)

def pack (p : J → ℚ) (lam s : I → ℚ) : AffVar I J → ℚ :=
  Sum.elim p (Sum.elim lam s)

def affineA [DecidableEq I] (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ) :
    AffRow I J → AffVar I J → ℚ
  | .inl i => pack (A i) (fun _ => 0) (fun k => if k = i then -1 else 0)
  | .inr (.inl j) => pack (fun _ => 0) (fun i => A i j) (fun _ => 0)
  | .inr (.inr _) => pack c b (fun _ => 0)

def affineB (b : I → ℚ) (c : J → ℚ) : AffRow I J → ℚ :=
  Sum.elim (fun i => -b i) (Sum.elim c (fun _ => 0))

def AffineValid {K L : Type} [Fintype L] (A : K → L → ℚ) (b : K → ℚ)
    (z : L → ℚ) : Prop :=
  (∀ j, 0 ≤ z j) ∧ ∀ i, dot (A i) z = b i

omit [Fintype I] [Fintype J] in
theorem pack_nonneg (p : J → ℚ) (lam s : I → ℚ) :
    (∀ j, 0 ≤ pack p lam s j) ↔
      (∀ j, 0 ≤ p j) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ s i) := by
  constructor
  · intro h; exact ⟨fun j => h (.inl j),fun i => h (.inr (.inl i)),fun i => h (.inr (.inr i))⟩
  · rintro ⟨hp,hl,hs⟩ (j|i|i) <;> first | exact hp _ | exact hl _ | exact hs _

theorem affine_iff [DecidableEq I] (A : I → J → ℚ) (b : I → ℚ) (c p : J → ℚ)
    (lam s : I → ℚ) :
    AffineValid (affineA A b c) (affineB b c) (pack p lam s) ↔
      (∀ j, 0 ≤ p j) ∧ (∀ i, s i = b i + dot (A i) p) ∧ Certified A b c p lam := by
  unfold AffineValid
  rw [pack_nonneg]
  have hrows : (∀ i, dot (affineA A b c i) (pack p lam s) = affineB b c i) ↔
    (∀ i, s i = b i + dot (A i) p) ∧ (∀ j, ∑ i, lam i * A i j = c j) ∧
      dot c p + dot lam b = 0 := by
    constructor
    · intro h
      refine ⟨fun i => ?_,fun j => ?_,?_⟩
      · have hh := h (.inl i)
        simp only [dot,Fintype.sum_sum_type,affineA,affineB,pack,Sum.elim_inl,Sum.elim_inr,
          zero_mul,sum_const_zero,zero_add,ite_mul,neg_mul,one_mul,sum_ite_eq',
          mem_univ,ite_true] at hh
        unfold dot
        linarith
      · simpa [dot,affineA,affineB,pack,mul_comm] using h (.inr (.inl j))
      · simpa [dot,affineA,affineB,pack,mul_comm] using h (.inr (.inr ()))
    · rintro ⟨hs,hd,hz⟩ (i|j|u)
      · simp only [dot,Fintype.sum_sum_type,affineA,affineB,pack,Sum.elim_inl,Sum.elim_inr,
          zero_mul,sum_const_zero,zero_add,ite_mul,neg_mul,one_mul,sum_ite_eq',
          mem_univ,ite_true]
        have hh := hs i
        unfold dot at hh
        linarith
      · simpa [dot,affineA,affineB,pack,mul_comm] using hd j
      · simpa [dot,affineA,affineB,pack,mul_comm] using hz
  rw [hrows]
  constructor
  · rintro ⟨⟨hp,hl,hs⟩,he,hd,hz⟩
    exact ⟨hp,he,fun i => (he i) ▸ hs i,hl,hd,hz⟩
  · rintro ⟨hp,he,hf,hl,hd,hz⟩
    exact ⟨⟨hp,hl,fun i => (he i).symm ▸ hf i⟩,he,hd,hz⟩

theorem affine_exists [DecidableEq I] (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ)
    (hf : ∃ x, Feasible A b x) (hb : ∃ L, ∀ x, Feasible A b x → L ≤ dot c x)
    (hn : ∀ x, Feasible A b x → ∀ j, 0 ≤ x j) :
    ∃ z, AffineValid (affineA A b c) (affineB b c) z := by
  obtain ⟨p,lam,h⟩ := certificate_exists A b c hf hb
  exact ⟨pack p lam (fun i => b i + dot (A i) p),
    (affine_iff A b c p lam _).2 ⟨hn _ h.1,fun _ => rfl,h⟩⟩

theorem affine_optimal [DecidableEq I] (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ)
    (z : AffVar I J → ℚ) (h : AffineValid (affineA A b c) (affineB b c) z) :
    let p := fun j => z (.inl j)
    Feasible A b p ∧ ∀ x, Feasible A b x → dot c p ≤ dot c x := by
  let p := fun j => z (.inl j)
  let lam := fun i => z (.inr (.inl i))
  let s := fun i => z (.inr (.inr i))
  have he : z = pack p lam s := by funext j; rcases j with j|i|i <;> rfl
  rw [he] at h
  have hc := ((affine_iff A b c p lam s).1 h).2.2
  exact ⟨hc.1,certified_optimal hc⟩

omit [Fintype I] [Fintype J] in
theorem affine_dimension (I J : Type) [Fintype I] [Fintype J] :
    Fintype.card (AffVar I J) = Fintype.card J + 2 * Fintype.card I ∧
      Fintype.card (AffRow I J) = Fintype.card I + Fintype.card J + 1 := by
  simp [AffVar,AffRow]
  omega

end PCTSP.CompactLPSolverV8
