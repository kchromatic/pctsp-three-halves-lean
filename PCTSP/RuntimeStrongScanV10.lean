module

public import PCTSP.RuntimeStrongGrowthCountV10
public import PCTSP.RuntimePreprocessV9

@[expose] public section

/-! Strong primitive-row operation counts for the native rooted pruning
and native reverse merger replay, in the same charging convention as
the raw growth's counted arithmetic implementation. -/
namespace PCTSP.RuntimeRootPrune.Counted
open ExecutableGrowthV8.Counted
open WTAP.Frontier.Flow WTAP.Frontier.ParityCut

def stepW (p : Params) (s : State) : Work State :=
  let a := findRows (fun mask => ⟨bad (p,s) mask,5⟩) p.2
  match a.val with
  | none => ⟨s,a.steps+1⟩
  | some mask => ⟨remove (p,s) mask,a.steps+4⟩

@[simp] theorem stepW_val (p : Params) (s : State) :
    (stepW p s).val = step p s := by
  unfold stepW step findBad
  simp only [findRows_val]
  split <;> rename_i hh <;> simp [hh]

theorem stepW_steps (p : Params) (s : State) : (stepW p s).steps ≤ 6*p.2.length+4 := by
  have hh := findRows_bound (fun mask => ⟨bad (p,s) mask,5⟩) p.2 5 (by simp)
  unfold stepW
  dsimp only
  split <;> dsimp only <;> omega

def iterateW (p : Params) (s : State) : ℕ → Work State
  | 0 => ⟨s,0⟩
  | j+1 => let a := iterateW p s j; let b := stepW p a.val; ⟨b.val,a.steps+b.steps⟩

theorem iterateW_val (p : Params) (s : State) (j : ℕ) :
    (iterateW p s j).val = (step p)^[j] s := by
  induction j with
  | zero => rfl
  | succ j ih => simp [iterateW,Function.iterate_succ_apply',ih]

theorem iterateW_bound (p : Params) (s : State) (j : ℕ) :
    (iterateW p s j).steps ≤ j*(6*p.2.length+4) := by
  induction j with
  | zero => simp [iterateW]
  | succ j ih =>
    simp only [iterateW,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ih (stepW_steps p _)

def pruneW (p : Input) : Work State := iterateW p.1 p.2 p.1.1.1.1

theorem pruneW_spec (p : Input) :
    (pruneW p).val = prune p ∧ (pruneW p).steps ≤ p.1.1.1.1*(6*p.1.2.length+4) :=
  ⟨iterateW_val _ _ _,iterateW_bound _ _ _⟩

end PCTSP.RuntimeRootPrune.Counted

namespace PCTSP.RuntimeScan.Counted
open ExecutableGrowthV8.Counted

/-- Each visited merger performs a constant number of finite-set
operations. Access by an index is counted as a primitive row lookup,
just as in the other counted modules. -/
def scanW (p : Input) : Work State :=
  (List.range p.1.2.length).foldl
    (fun s i => ⟨visitIndex p.1 s.val i,s.steps+8⟩) ⟨init p,0⟩

private theorem scanW_fold (p : Params) (ls : List ℕ) (s : Work State) :
    (ls.foldl (fun w i => ⟨visitIndex p w.val i,w.steps+8⟩) s).val =
      ls.foldl (visitIndex p) s.val ∧
    (ls.foldl (fun w i => ⟨visitIndex p w.val i,w.steps+8⟩) s).steps =
      s.steps+8*ls.length := by
  induction ls generalizing s with
  | nil => simp
  | cons i t ih =>
    simpa [List.foldl_cons,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih ⟨visitIndex p s.val i,s.steps+8⟩

theorem scanW_spec (p : Input) :
    (scanW p).val = scan p ∧ (scanW p).steps = 8*p.1.2.length := by
  simpa [scanW,scan] using scanW_fold p.1 (List.range p.1.2.length) ⟨init p,0⟩

end PCTSP.RuntimeScan.Counted

namespace PCTSP.RuntimePreprocess
open RuntimeGrowthTape
open Finset Growth
set_option linter.unusedSectionVars false

theorem frozen_length (s : GrowthState) : (frozen s).length ≤ (rows s).length := by
  simp [frozen,List.length_filter_le]

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)
local notation "inp" => packInput v e g Q flag c β

theorem growthOutput_shape
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty) (base : Q.Nonempty)
    (hc : ∀ a, 0 ≤ c a) (hb : ∀ a, 0 ≤ β a) :
    (frozen (full inp)).length ≤ 2*N ∧ (log (full inp)).length ≤ 2*N := by
  rw [← fullUnguarded_eq v e conn base hc hb]
  have h := unguarded_prefix_bounds (flag:=flag) v e conn base hc hb (iterations inp)
  exact ⟨(frozen_length _).trans h.2.1,h.2.2⟩

#print axioms RuntimeRootPrune.Counted.pruneW_spec
#print axioms RuntimeScan.Counted.scanW_spec
#print axioms growthOutput_shape
end PCTSP.RuntimePreprocess
