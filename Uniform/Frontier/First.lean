module

public import Uniform.Frontier.ChoiceSpec
public import Uniform.Frontier.CompileLP

@[expose] public section


/-!
Select the first successful test in increasing address order. The
default address is a parameter. This covers ties at bin boundaries,
empty scans and missing parents with the original scan semantics.
-/
namespace WTAP.Frontier.Selection
open WTAP.Time Schedule.Choice Turing.MultiTapeTM ComputableInPolyTime

def first (n : ℕ) (f : ℕ → Bool) (d : ℕ) := ((List.range n).find? f).getD d

theorem first_spec {n : ℕ} (f : ℕ → Bool) (g : Fin n → Bool)
    (h : ∀ i : Fin n, f i.val = g i) (d : ℕ) :
    first n f d = ((scan g (List.finRange n)).1.map Fin.val).getD d := by
  have eq : List.range n = (List.finRange n).map Fin.val := by
    rw [← List.ofFn_eq_map]
    simpa using (Codec.tabulate (n := n) (f := id) (g := Fin.val) (fun _ => rfl))
  rw [first,eq,List.find?_map,(scan_spec _ _).1,show f ∘ Fin.val = g from funext h]

theorem first_bound (n : ℕ) (f : ℕ → Bool) (d : ℕ) : first n f d ≤ d + n := by
  unfold first
  cases h : (List.range n).find? f with
  | none => exact Nat.le_add_right _ _
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some h)
    exact hi.le.trans (Nat.le_add_left _ _)

theorem readFirst (xs : List ℕ) (f : ℕ → Bool) (d : ℕ) :
    ((xs.filter f ++ [d]).getD 0 0) = (xs.find? f).getD d := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : f a <;> simp [h,← ih]

theorem first_time {γ : Type} {src : γ ↪ Tape} {n d : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableInPolyTime n src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hf : ComputableInPolyTime (fun z : γ × ℕ => f z.1 z.2) (encProd src encUnary) encBool) :
    ComputableInPolyTime (fun z => first (n z) (f z) (d z)) src encUnary := by
  have xs := filterWithInput (test := f) (range.comp hn) hf
  have ys := (listAppend encUnary).comp (xs.prod ((cons encUnary).comp (hd.prod (const []))))
  apply (listGetDWithInput ys (const 0) 0).of_enc_eq
  intro z
  exact congrArg encUnary (readFirst (List.range (n z)) (f z) (d z)).symm

#print axioms first_spec
#print axioms first_time
end WTAP.Frontier.Selection
