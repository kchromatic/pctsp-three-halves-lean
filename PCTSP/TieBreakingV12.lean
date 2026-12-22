module

public import PCTSP.IntegerThresholdV12
public import PCTSP.Recover
public import PCTSP.ExecutableRestoreV8
public import Mathlib.Combinatorics.Colex

@[expose] public section

/-! Exact tie-breaking and value-only recovery in manuscript Section 6.
The free interior remains free. There are no calls to a second value
oracle: the residue of the first optimum identifies the exterior, and
each forest edge is reconstructed by one fundamental cut parity test. -/
namespace PCTSP.TieBreaking
open Finset Model
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {E : Type} [DecidableEq E] [Fintype E]

/-- Number the unprotected labels below k, with no repeated number. -/
def Numbering (D : Finset E) (i : E → ℕ) (k : ℕ) : Prop :=
  (∀ e, e ∉ D → i e < k) ∧
  (∀ e f, e ∉ D → f ∉ D → i e = i f → e = f)

/-- A numbering of exactly the nonforest edge labels exists even when
the exterior is empty. -/
theorem exists_numbering (D : Finset E) :
    ∃ i : E → ℕ, Numbering D i (univ \ D).card := by
  classical
  let L : Finset E := univ \ D
  let f := Fintype.equivFin (↑L : Type)
  let i := fun e => if h : e ∈ L then (f ⟨e,h⟩).val else 0
  have hc : Fintype.card (↑L : Type) = L.card := Fintype.card_coe _
  refine ⟨i,fun e he => ?_,fun e f' he hf h => ?_⟩
  · have hh : e ∈ L := by simp [L,he]
    have hl := (f ⟨e,hh⟩).isLt
    change i e < L.card
    dsimp only [i]
    rw [dif_pos hh,←hc]
    exact hl
  · have he' : e ∈ L := by simp [L,he]
    have hf' : f' ∈ L := by simp [L,hf]
    simp only [i,he',hf',dif_pos] at h
    exact congrArg Subtype.val (f.injective (Fin.ext h))

/-- Code is insensitive to edges in the zero-price forest D. -/
def code (D : Finset E) (i : E → ℕ) (J : Finset E) : ℕ :=
  ∑ e ∈ J \ D, 2 ^ i e

def bits (D : Finset E) (i : E → ℕ) (k n : ℕ) : Finset E :=
  univ.filter (fun e => e ∉ D ∧ (n % 2^k).testBit (i e))

theorem code_image {D J : Finset E} {i : E → ℕ} {k : ℕ} (h : Numbering D i k) :
    code D i J = ∑ n ∈ (J \ D).image i, 2 ^ n := by
  unfold code
  rw [sum_image]
  intro e he f hf hef
  exact h.2 e f (mem_sdiff.mp he).2 (mem_sdiff.mp hf).2 hef

private theorem sum_range_pow_add_one (k : ℕ) :
    (∑ i ∈ range k, (2:ℕ)^i) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    omega

/-- All the recovery information fits in the low k bits. -/
theorem code_lt {D J : Finset E} {i : E → ℕ} {k : ℕ} (h : Numbering D i k) :
    code D i J < 2 ^ k := by
  rw [code_image h]
  have hs : (J \ D).image i ⊆ range k := by
    intro n hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (h.1 e (mem_sdiff.mp he).2)
  have he := sum_le_sum_of_subset_of_nonneg hs (f := fun i : ℕ => 2^i) (fun _ _ _ => Nat.zero_le _)
  have hh := sum_range_pow_add_one k
  omega

/-- The residue of the perturbed integer objective exactly decodes J\D. -/
theorem bits_recover {D J : Finset E} {i : E → ℕ} {k : ℕ} (h : Numbering D i k) (s : ℕ) :
    bits D i k (2^k * s + code D i J) = J \ D := by
  have hm : (2^k * s + code D i J) % (2^k) = code D i J := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (code_lt h)]
  have he : (code D i J).bitIndices.toFinset = (J \ D).image i := by
    rw [code_image h,toFinset_bitIndices_sum_two_pow]
  ext e
  simp only [bits,mem_filter,mem_univ,true_and,hm,mem_sdiff]
  by_cases hd : e ∈ D
  · simp [hd]
  · simp only [hd,not_false_eq_true,true_and,and_true]
    rw [← Nat.mem_bitIndices,← List.mem_toFinset,he]
    constructor
    · intro he'
      obtain ⟨f,hf,hfe⟩ := mem_image.mp he'
      have h' := h.2 f e (mem_sdiff.mp hf).2 hd hfe
      simpa [h'] using (mem_sdiff.mp hf).1
    · intro hJ
      exact mem_image.mpr ⟨e,mem_sdiff.mpr ⟨hJ,hd⟩,rfl⟩

/-- Perturbed lengths/tolls after clearing the original denominators. -/
def length (D : Finset E) (i : E → ℕ) (k d : ℕ) (l : E → ℚ) (e : E) : ℚ :=
  (2^k : ℕ) * (d : ℚ) * l e + if e ∈ D then 0 else (2 ^ i e : ℕ)

def toll {V : Type} (k d : ℕ) (w : Finset V → ℚ) (C : Finset V) : ℚ :=
  (2^k : ℕ) * (d : ℚ) * w C

theorem length_free {D : Finset E} {l : E → ℚ} (hl0 : ∀ e ∈ D,l e = 0)
    (i : E → ℕ) (k d : ℕ) :
    ∀ e ∈ D,length D i k d l e = 0 := by
  intro e he
  simp [length,hl0 e he,he]

theorem length_nonneg {D : Finset E} {l : E → ℚ} (hl : ∀ e,0 ≤ l e)
    (i : E → ℕ) (k d : ℕ) : ∀ e,0 ≤ length D i k d l e := by
  intro e
  unfold length
  apply add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hl e))
  split <;> positivity

/-- Nonnegative lengths and tolls stay nonnegative; all cuts that
found free edges in the protected forest still do so. -/
theorem free_inside {V : Type} [DecidableEq V] [Fintype V] {g : Graph V E}
    {U : Finset (Finset V)} {D : Finset E} {l : E → ℚ}
    (hD : Contraction.FreeInterior g U (ExecutableRestoreV8.indicator D))
    (hl0 : ∀ e ∈ D,l e = 0) (i : E → ℕ) (k d : ℕ) :
    Contraction.FreeInterior g U (length D i k d l) := by
  intro C hc S hs hn
  obtain ⟨e,he,ha,hb,h0⟩ := hD C hc S hs hn
  have hmem : e ∈ D := by
    by_contra h
    simp [ExecutableRestoreV8.indicator,h] at h0
  exact ⟨e,he,ha,hb,length_free hl0 i k d e hmem⟩

theorem toll_nonneg {V : Type} {w : Finset V → ℚ} {C : Finset V}
    (hw : 0 ≤ w C) (k d : ℕ) : 0 ≤ toll k d w C :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hw

section Graph
variable {V : Type} [DecidableEq V] [Fintype V]
variable (g : Graph V E) (D : Finset E) (i : E → ℕ) (k d : ℕ)
variable (l : E → ℚ) (U : Finset (Finset V)) (w : Finset V → ℚ)

theorem score_pert (J : Finset E) :
    score g (length D i k d l) U (toll k d w) J =
      (2^k : ℕ) * ((d : ℚ) * score g l U w J) + (code D i J : ℚ) := by
  unfold score
  rw [cost_ind,cost_ind]
  have h₁ : ∑ e ∈ J, length D i k d l e =
      ((2^k : ℕ) * (d : ℚ)) * ∑ e ∈ J,l e + (code D i J : ℚ) := by
    unfold length code
    rw [sum_add_distrib,← Finset.mul_sum]
    congr 1
    push_cast
    rw [show J \ D = J.filter (fun e => e ∉ D) by ext e; simp]
    rw [sum_filter]
    apply sum_congr rfl
    intro e he
    by_cases h : e ∈ D <;> simp [h]
  have h₂ : ∑ S ∈ U, toll k d w S * max (mass (ind J) (g.cut S)-2) 0 =
      ((2^k : ℕ) * (d : ℚ)) * ∑ S ∈ U,w S * max (mass (ind J) (g.cut S)-2) 0 := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro C hC
    unfold toll
    ring
  rw [h₁,h₂]
  ring

/-- The perturbed objective is an integral value encoding with no carry
from the exterior code. -/
theorem score_pert_grid (J : Finset E) (s : ℕ)
    (hs : (d : ℚ) * score g l U w J = s) :
    score g (length D i k d l) U (toll k d w) J = ((2^k*s+code D i J : ℕ) : ℚ) := by
  rw [score_pert,hs]
  push_cast
  rfl

/-- One perturbed minimizer is necessarily an original minimizer. -/
theorem best_original {T : Finset V} {J : Finset E}
    (hd : 0 < d) (hi : Numbering D i k)
    (grid : ∀ H : Finset E, ∃ s : ℕ,(d : ℚ) * score g l U w H = s)
    (hJ : Best g T (length D i k d l) U (toll k d w) J) :
    Best g T l U w J := by
  refine ⟨hJ.1,fun H hH => ?_⟩
  obtain ⟨x,hx⟩ := grid J
  obtain ⟨y,hy⟩ := grid H
  have hp := hJ.2 H hH
  rw [score_pert_grid g D i k d l U w J x hx,score_pert_grid g D i k d l U w H y hy] at hp
  have hn : 2^k*x+code D i J ≤ 2^k*y+code D i H := by exact_mod_cast hp
  have hxy : x ≤ y := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (2^k) (show y+1 ≤ x by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    have he := code_lt (J:=H) hi
    omega
  have hq : (d:ℚ)*score g l U w J ≤ (d:ℚ)*score g l U w H := by
    rw [hx,hy]
    exact_mod_cast hxy
  exact le_of_mul_le_mul_left hq (by exact_mod_cast hd)

end Graph

section Recover
variable {V : Type} [DecidableEq V] [Fintype V] (g : Graph V E)
variable (D : Finset E) (i : E → ℕ) (k d : ℕ)
variable (l : E → ℚ) (U : Finset (Finset V)) (w : Finset V → ℚ)
variable (T : Finset V) (vs : List V) (es : List E)

def shore (e : E) : Finset V := ExecutableRestoreV8.side g D e vs es

theorem fundamental (hD : ExecutableRestoreV8.Acyclic g D)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) :
    Recovery.Fundamental g D (shore g D vs es) := by
  intro e h
  exact (ExecutableRestoreV8.side_spec (C:=univ) hD (fun _ _ => ⟨mem_univ _,mem_univ _⟩)
    vs es hv he h).2

/-- Recover the whole join from the perturbed optimal integer value.
Only the low-bit test and forest parity completion are needed. -/
def recover (q : ℕ) : Finset E :=
  Recovery.complete g T D (shore g D vs es) (bits D i k q ∪ D)

theorem recover_eq (hD : ExecutableRestoreV8.Acyclic g D)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) (hi : Numbering D i k)
    {J : Finset E} (hJ : Join g T J) (s : ℕ) :
    recover g D i k T vs es (2^k*s+code D i J) = J := by
  unfold recover
  rw [bits_recover hi]
  apply Recovery.complete_eq (fundamental g D vs es hD hv he) hJ
  · intro e he
    by_cases hd : e ∈ D
    · exact mem_union_right _ hd
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he,hd⟩)
  · intro e he
    have hh := mem_sdiff.mp he
    rcases mem_union.mp hh.1 with h|h
    · exact (mem_sdiff.mp h).1
    · exact False.elim (hh.2 h)

/-- The minimum value of a single perturbed problem gives an original
optimal join, including the recovered free-forest edges. -/
theorem optimize_from_value (hD : ExecutableRestoreV8.Acyclic g D)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) (hi : Numbering D i k) (hd : 0 < d)
    (grid : ∀ H : Finset E, ∃ s : ℕ,(d : ℚ) * score g l U w H = s)
    (q : ℚ)
    (hq : ∃ J, Best g T (length D i k d l) U (toll k d w) J ∧
      score g (length D i k d l) U (toll k d w) J = q ∧ Minimal g T J) :
    ∃ n : ℕ, q = n ∧ Best g T l U w (recover g D i k T vs es n) ∧
      Minimal g T (recover g D i k T vs es n) := by
  obtain ⟨J,hJ,hval,hmin⟩ := hq
  obtain ⟨s,hs⟩ := grid J
  refine ⟨2^k*s+code D i J,?_ ,?_⟩
  · rw [← hval]
    exact score_pert_grid g D i k d l U w J s hs
  · rw [recover_eq g D i k T vs es hD hv he hi hJ.1 s]
    exact ⟨best_original g D i k d l U w hd hi grid hJ,hmin⟩

/-- The perturbed epigraph minimum is the integer encoding of an
optimal forest. This theorem only needs the epigraph optimum value;
the returned forest is decoded from that value, not from its vertex. -/
theorem recover_epigraph_value (hD : ExecutableRestoreV8.Acyclic g D)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) (hi : Numbering D i k) (hd : 0 < d)
    (grid : ∀ H : Finset E, ∃ s : ℕ,(d : ℚ) * score g l U w H = s)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C)
    (hf : Contraction.FreeInterior g U (ExecutableRestoreV8.indicator D))
    (hl0 : ∀ e ∈ D,l e = 0) (hl : ∀ e,0 ≤ l e) (hw : ∀ C ∈ U,0 ≤ w C)
    {z : E → ℚ} {σ : Finset V → ℚ}
    (hopt : EpigraphV6.Optimal g T (length D i k d l) U (toll k d w) z σ) :
    ∃ n : ℕ, EpigraphV6.val (length D i k d l) U (toll k d w) z σ = n ∧
      Best g T l U w (recover g D i k T vs es n) ∧ Minimal g T (recover g D i k T vs es n) := by
  have hw' : ∀ C ∈ U, 0 ≤ toll k d w C := fun C hC => toll_nonneg (hw C hC) k d
  have hf' := free_inside hf hl0 i k d
  have hl' := length_nonneg (D:=D) hl i k d
  have hz : EJ.Feas g T z := ⟨fun e => (hopt.1.1.1 e).1,hopt.1.1.2⟩
  obtain ⟨J,hJ,hmin,hcomp⟩ := TwinStep.uniform lam ht hf' hl' hw' hz
  have hval : score g (length D i k d l) U (toll k d w) J =
      EpigraphV6.val (length D i k d l) U (toll k d w) z σ := by
    apply le_antisymm ((hcomp z hz).trans (EpigraphV6.energy_le hopt.1 hw'))
    have hh := hopt.2 (ind J) (EpigraphV6.slack g (ind J))
      (EpigraphV6.feasible_slack (Interpolation.admissible_ind hJ.1))
    simpa [EpigraphV6.val,EpigraphV6.slack,score] using hh
  exact optimize_from_value g D i k d l U w T vs es hD hv he hi hd grid _ ⟨J,hJ,hval,hmin⟩

end Recover
#print axioms bits_recover
#print axioms score_pert
#print axioms optimize_from_value
#print axioms recover_epigraph_value
#print axioms exists_numbering
end PCTSP.TieBreaking
