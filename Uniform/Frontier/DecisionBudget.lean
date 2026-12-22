module

public import Uniform.Frontier.DecisionInput

@[expose] public section

/-!
Derive the margin budget from the input itself. The maximum of the
denominator and all right-hand sides is taken in binary. Only its bit
length and the dimensions enter the unary budget calculation.
-/
namespace WTAP.Frontier.Decision
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

def width (z : Data) : ℕ := ((z.2.1 :: z.2.2.1).foldl max 0).size

def budget (z : Data) : ℕ :=
  (z.1 + 2) * (width z + (2 * (z.2.2.1.length + 1) + (z.1 + 1) + 1) + 2)

theorem width_time : ComputableInPolyTime width dataEnc encUnary := by
  have z := (id' (encIn := dataEnc)).snd'
  exact binary_size.comp (Trimming.maximum_time.comp
    ((cons encNat).comp (z.fst'.prod z.snd'.fst')))

theorem budget_time : ComputableInPolyTime budget dataEnc encUnary := by
  have z := id' (encIn := dataEnc)
  have m := (length_list encNat).comp z.snd'.snd'.fst'
  have k := unary_succ.comp (unary_add' (unary_mul' (const 2) (unary_succ.comp m))
    (unary_succ.comp z.fst'))
  exact unary_mul' (unary_add' z.fst' (const 2)) (unary_add' (unary_add' width_time k) (const 2))

private theorem fold_bound (xs : List ℕ) (a : ℕ) :
    a ≤ xs.foldl max a ∧ ∀ x ∈ xs, x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hl,hr⟩ := ih (max a y)
    refine ⟨(le_max_left _ _).trans hl,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | h
    · exact (le_max_right _ _).trans hl
    · exact hr x h

variable {I J : Type} [Fintype I] [Fintype J] (cols : List I) (rows : List J)
  (A : Schedule.System I J) (hc : cols.Nodup) (mc : ∀ i, i ∈ cols)
  (hr : rows.Nodup) (mr : ∀ j, j ∈ rows)

include mr in
omit [Fintype I] [Fintype J] in
theorem width_spec : A.Size (width (encode cols rows A)) := by
  let xs := A.den :: rows.map A.rhs
  have h (x : ℕ) (hx : x ∈ xs) : x ≤ 2 ^ width (encode cols rows A) :=
    ((fold_bound xs 0).2 x hx).trans (Nat.size_le.mp (le_refl (xs.foldl max 0).size)).le
  exact ⟨h _ List.mem_cons_self,fun j =>
    h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (mr j)))⟩

include hc mc hr mr in
theorem budget_spec : ∃ B, A.Size B ∧ budget (encode cols rows A) = Alternative.budget I J B := by
  have hi : cols.length = Fintype.card I := by
    simpa using Fintype.card_congr (enumeration cols hc mc)
  have hj : rows.length = Fintype.card J := by
    simpa using Fintype.card_congr (enumeration rows hr mr)
  refine ⟨_,width_spec cols rows A mr,?_⟩
  simp only [budget,encode,List.length_map,hi,hj,Alternative.budget]

#print axioms budget_time
#print axioms budget_spec
end WTAP.Frontier.Decision
