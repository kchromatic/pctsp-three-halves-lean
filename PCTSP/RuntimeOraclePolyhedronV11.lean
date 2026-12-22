module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeOracleLPV10
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-!
The semantic promise in GoodOracle actually implies a finite polyhedral
presentation with bounded row widths, even though F itself need not be
given as a system (or even decidable). The objective-bound query used
to freeze the separator is computed without access to F.
-/
namespace PCTSP.RuntimeOracleLP
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDiscountedSeparator (Primal primalEnc LinearRow linearRowEnc accepts)
open Finset Matrix
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

abbrev Coord (dim : ℕ × ℕ) := Fin dim.1 ⊕ Fin dim.2

def vector (dim : ℕ × ℕ) (q : Primal) : Coord dim → ℚ :=
  Sum.elim (fun i => q.1.getD i.val 0) (fun i => q.2.getD i.val 0)

def primal {dim : ℕ × ℕ} (x : Coord dim → ℚ) : Primal :=
  (List.ofFn (fun i => x (.inl i)), List.ofFn (fun i => x (.inr i)))

@[simp] theorem primal_sized {dim : ℕ × ℕ} (x : Coord dim → ℚ) :
    Sized dim (primal x) := by simp [Sized,primal]

@[simp] theorem vector_primal {dim : ℕ × ℕ} (x : Coord dim → ℚ) :
    vector dim (primal x) = x := by
  funext i
  cases i with
  | inl i =>
    simp only [vector,Sum.elim_inl,primal]
    rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_ofFn]
  | inr i =>
    simp only [vector,Sum.elim_inr,primal]
    rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_ofFn]

theorem primal_vector {dim : ℕ × ℕ} {q : Primal} (h : Sized dim q) :
    primal (vector dim q) = q := by
  refine Prod.ext ?_ ?_
  · apply List.ext_getElem
    · simp [primal,h.1]
    · intro i hi hj
      simp only [primal,List.getElem_ofFn,vector,Sum.elim_inl]
      exact List.getD_eq_getElem q.1 0 hj
  · apply List.ext_getElem
    · simp [primal,h.2]
    · intro i hi hj
      simp only [primal,List.getElem_ofFn,vector,Sum.elim_inr]
      exact List.getD_eq_getElem q.2 0 hj

theorem objective_primal {dim : ℕ × ℕ} (x y : Coord dim → ℚ) :
    objective (primal x) (primal y) = x ⬝ᵥ y := by
  unfold objective primal
  have h₁ := ratDot_values (Equiv.refl (Fin dim.1))
    (fun i => x (.inl i)) (fun i => y (.inl i))
  have h₂ := ratDot_values (Equiv.refl (Fin dim.2))
    (fun i => x (.inr i)) (fun i => y (.inr i))
  change ratDot (List.ofFn (fun i : Fin dim.1 => x (.inl i)))
    (List.ofFn (fun i : Fin dim.1 => y (.inl i))) = _ at h₁
  change ratDot (List.ofFn (fun i : Fin dim.2 => x (.inr i)))
    (List.ofFn (fun i : Fin dim.2 => y (.inr i))) = _ at h₂
  rw [h₁,h₂]
  simp [PCTSP.cost,dotProduct,Fintype.sum_sum_type]

theorem objective_vector {dim : ℕ × ℕ} {c q : Primal} (hc : Sized dim c)
    (hq : Sized dim q) : objective c q = vector dim c ⬝ᵥ vector dim q := by
  simpa only [primal_vector hc,primal_vector hq] using
    objective_primal (vector dim c) (vector dim q)

def upperBound (c : Primal) (R : ℚ) : ℚ :=
  R * ((c.1.map abs).sum + (c.2.map abs).sum)

theorem upperBound_time : ComputableInPolyTime (fun z : Primal × ℚ => upperBound z.1 z.2)
    (encProd primalEnc encRat) encRat := by
  let e := encProd primalEnc encRat
  let p := id' (encIn := e)
  -- Absolute value of a rational uses one comparison and a negation.
  have abs_time : ComputableInPolyTime (abs : ℚ → ℚ) encRat encRat := by
    let i := id' (encIn := encRat)
    have h := (rat_le' i (const 0)).ite (rat_sub' (const 0) i) i
    exact h.of_enc_eq (by
      intro x
      by_cases hx : x ≤ 0
      · simp [hx,abs_of_nonpos hx]
      · simp [hx,abs_of_nonneg (le_of_lt (lt_of_not_ge hx))])
  have h₁ := rat_sum.comp ((map abs_time).comp p.fst'.fst')
  have h₂ := rat_sum.comp ((map abs_time).comp p.fst'.snd')
  exact rat_mul' p.snd' (rat_add' h₁ h₂)

theorem bound_coords {dim : ℕ × ℕ} {R : ℚ} {q : Primal} (hq : Sized dim q)
    (h₁ : ∀ t ∈ q.1, |t| ≤ R) (h₂ : ∀ t ∈ q.2, |t| ≤ R) :
    ∀ i, |vector dim q i| ≤ R := by
  intro i
  cases i with
  | inl j =>
    simp only [vector,Sum.elim_inl]
    rw [List.getD_eq_getElem _ _ (by simpa [hq.1] using j.isLt)]
    exact h₁ _ (List.getElem_mem _)
  | inr j =>
    simp only [vector,Sum.elim_inr]
    rw [List.getD_eq_getElem _ _ (by simpa [hq.2] using j.isLt)]
    exact h₂ _ (List.getElem_mem _)

theorem upperBound_vector {dim : ℕ × ℕ} {c : Primal} (hc : Sized dim c) (R : ℚ) :
    upperBound c R = R * ∑ i, |vector dim c i| := by
  conv_lhs => rw [← primal_vector hc]
  simp [upperBound,primal,List.map_ofFn,List.sum_ofFn,Fintype.sum_sum_type]

theorem objective_abs_le_upperBound {dim : ℕ × ℕ} {c q : Primal} (hc : Sized dim c)
    (hq : Sized dim q) {R : ℚ} (h₁ : ∀ t ∈ q.1, |t| ≤ R) (h₂ : ∀ t ∈ q.2, |t| ≤ R) :
    |objective c q| ≤ upperBound c R := by
  rw [objective_vector hc hq,upperBound_vector hc]
  calc
    |vector dim c ⬝ᵥ vector dim q| ≤ ∑ i, |vector dim c i * vector dim q i| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |vector dim c i| * R := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bound_coords hq h₁ h₂ i) (abs_nonneg _)
    _ = _ := by rw [← sum_mul,mul_comm]

def freezeWidth {A : Type} (ea : A ↪ List Bool) (a : A) (c : Primal) (R : ℚ) (C d : ℕ) :
    ℕ := C * ((ea a).length + (encRat (upperBound c R)).length + 1)^d

/-- All feasible points accept every row with the given shape and width
that is valid for F. This is a finite collection independently of the
sizes of arbitrary query points. -/
theorem finite_rows (dim : ℕ × ℕ) (F : Primal → Prop) (B : ℕ) :
    {r : LinearRow | Sized dim r.1 ∧ (linearRowEnc r).length ≤ B ∧
        ∀ q, F q → accepts r q}.Finite := by
  apply Set.Finite.subset ((List.finite_length_le Bool B).preimage
    (fun _ _ _ _ h => linearRowEnc.injective h))
  intro r hr
  exact hr.2.1

noncomputable def frozenRows {A : Type} (ea : A ↪ List Bool) (a : A) (dim : ℕ × ℕ)
    (c : Primal) (R : ℚ) (F : Primal → Prop) (C d : ℕ) : Finset LinearRow :=
  (finite_rows dim F (freezeWidth ea a c R C d)).toFinset

theorem mem_frozenRows {A : Type} (ea : A ↪ List Bool) (a : A) (dim : ℕ × ℕ)
    (c : Primal) (R : ℚ) (F : Primal → Prop) (C d : ℕ) (r : LinearRow) :
    r ∈ frozenRows ea a dim c R F C d ↔ Sized dim r.1 ∧
        (linearRowEnc r).length ≤ freezeWidth ea a c R C d ∧
        ∀ q, F q → accepts r q :=
  Set.Finite.mem_toFinset _

/-- The good-oracle promise suffices to realize F as the finite rational
system of all bounded-width valid rows. This step does not enumerate
the rows and does not claim their list has polynomial cardinality. -/
theorem goodOracle_polyhedron {A : Type} {ea : A ↪ List Bool} {a : A}
    {sep : A × (Primal × ℚ) → Option LinearRow} {dim : ℕ × ℕ}
    {c : Primal} {R : ℚ} {F : Primal → Prop} {C d : ℕ}
    (h : GoodOracle ea a sep dim c R F C d) :
    (∀ r ∈ frozenRows ea a dim c R F C d,
      Sized dim r.1 ∧ (linearRowEnc r).length ≤ freezeWidth ea a c R C d) ∧
    ∀ q, F q ↔ Sized dim q ∧ ∀ r ∈ frozenRows ea a dim c R F C d, accepts r q := by
  have hF : ∀ q, F q → objective c q ≤ upperBound c R := by
    intro q hf
    obtain ⟨hs,h₁,h₂⟩ := h.2.2.1 q hf
    exact (le_abs_self _).trans (objective_abs_le_upperBound h.1 hs h₁ h₂)
  constructor
  · intro r hr
    obtain ⟨hs,hb,_⟩ := (mem_frozenRows ea a dim c R F C d r).mp hr
    exact ⟨hs,hb⟩
  intro q
  constructor
  · intro hf
    exact ⟨(h.2.2.1 q hf).1,fun r hr => ((mem_frozenRows ea a dim c R F C d r).mp hr).2.2 q hf⟩
  · rintro ⟨hs,hrows⟩
    rcases h.2.2.2 q (upperBound c R) hs with ⟨_,hf,_⟩ | ⟨row,_,hrsz,hn,hvalid,hbits⟩
    · exact hf
    · exact False.elim (hn (hrows row ((mem_frozenRows ea a dim c R F C d row).mpr
        ⟨hrsz,hbits,fun x hx => hvalid x hx (hF x hx)⟩)))

#print axioms goodOracle_polyhedron
end PCTSP.RuntimeOracleLP
