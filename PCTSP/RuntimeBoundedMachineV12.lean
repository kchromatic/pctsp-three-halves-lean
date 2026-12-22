module

public import PCTSP.GrowthCountV8
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow

@[expose] public section

/-! A bounded-tape replay interface. The operation measure charges every
transition of a fixed finite multitape machine and reading/writing one
binary symbol as one elementary action. It is not a time bound for the
Lean evaluator (the transition relation is classical in CSLib).
A caller must separately account for conversion between structured
arithmetic objects and bounded-length bit tapes. -/
namespace PCTSP.RuntimeBoundedMachine
open Turing Turing.MultiTapeTM ExecutableGrowthV8.Counted

/-- Execute precisely the chosen bounded number of transitions. Halting
states remain unchanged, so padding to an upper bound is harmless. -/
noncomputable def replay {k : ℕ} {S : Type} (tm : MultiTapeTM k Bool S)
    (w : List Bool) (t : ℕ) : Work (List Bool) :=
  ⟨(tm.runFrom (tm.initCfg w) t).output,
    (k+3)*t+w.length+1⟩

theorem replay_spec {k : ℕ} {S : Type} {tm : MultiTapeTM k Bool S}
    {w z : List Bool} {t s : ℕ} (h : tm.ComputesInTimeAndSpace w z t s)
    {t' : ℕ} (ht : t ≤ t') :
    (replay tm w t').val = z ∧ (replay tm w t').steps = (k+3)*t'+w.length+1 := by
  obtain ⟨p,hhead,hhalt,hout,hpt,_⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h
  have heq : tm.runFrom (tm.initCfg w) p.length = p.last := by
    rw [← hhead,runPath_last_eq_runFrom]
  have hhalt' : (tm.runFrom (tm.initCfg w) p.length).Halted := heq ▸ hhalt
  unfold replay
  simp only
  rw [runFrom_eq_of_halt tm _ (hpt.trans ht) hhalt',heq,hout]
  exact ⟨rfl,True.intro⟩

/-- All input-independent constants are fixed by the original polynomial
bit-time certificate. Bounding the tape independently of weights now
bounds the counted replay; the statement exposes the returned bits so
it can be composed with an explicit decoder. -/
theorem exists_replay {α β : Type} {f : α → β}
    {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    (h : ComputableInPolyTime f ei eo) :
    ∃ (simulate : α → ℕ → Work (List Bool)) (c d : ℕ),
      ∀ a l, (ei a).length ≤ l →
        (simulate a l).val = eo (f a) ∧
        (simulate a l).steps ≤ c*(l+1)^d+c*(l+1) ∧
        (eo (f a)).length ≤ c*(l+1)^d := by
  obtain ⟨d,C,⟨k,S,_,tm,hRun⟩,hLen⟩ := h.exists_computableInO_pow
  let t (l : ℕ) := C*((l+1)^d+1)
  let sim (a : α) (l : ℕ) := replay tm (ei a) (t l)
  refine ⟨sim,2*(k+3)*C+1,d,?_⟩
  intro a l hl
  have hpow : ((ei a).length+1)^d ≤ (l+1)^d := Nat.pow_le_pow_left (by omega) _
  have ht : C*(((ei a).length+1)^d+1) ≤ t l := by
    unfold t
    gcongr
  have hs := replay_spec (hRun a) ht
  refine ⟨hs.1,?_,?_⟩
  · change (replay tm (ei a) (t l)).steps ≤ _
    rw [hs.2]
    have hp : 1 ≤ (l+1)^d := Nat.succ_le_of_lt (by positivity)
    unfold t
    calc
      _ ≤ (k+3)*C*(2*(l+1)^d)+(l+1) := by
        have h1 := Nat.mul_le_mul_left ((k+3)*C) (show (l+1)^d+1 ≤ 2*(l+1)^d by omega)
        rw [← Nat.mul_assoc]
        omega
      _ ≤ (2*(k+3)*C+1)*(l+1)^d+(2*(k+3)*C+1)*(l+1) := by
        rw [show (k+3)*C*(2*(l+1)^d) = (2*(k+3)*C)*(l+1)^d by ring]
        gcongr
        · omega
        · exact Nat.le_mul_of_pos_left _ (by omega)

  · have hh := hLen a
    have ht' : C*(((ei a).length+1)^d+1) ≤ C*((l+1)^d+1) := by gcongr
    have hp : 1 ≤ (l+1)^d := Nat.succ_le_of_lt (by positivity)
    calc
      _ ≤ C*((l+1)^d+1) := hh.trans ht'
      _ ≤ (2*(k+3)*C+1)*(l+1)^d := by
        have h1 := Nat.mul_le_mul_left C hp
        have h2 := Nat.mul_le_mul_right ((l+1)^d) (show 2*C ≤ 2*(k+3)*C+1 by nlinarith)
        nlinarith only [h1,h2]

#print axioms replay_spec
#print axioms exists_replay
end PCTSP.RuntimeBoundedMachine
