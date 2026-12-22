module

public import PCTSP.RuntimeLPFreeReferenceV10
public import PCTSP.Tightness

@[expose] public section

/-! A concrete kernel-checked execution of the simultaneous-event tight
example with prize four and travel cost three. -/
namespace PCTSP.RuntimeLPFree.TightExample
open Finset Model
set_option maxHeartbeats 1500000

def input : Input := ((2,[(0,1)]),(0,([3],[0,4])))

/-- Actual raw execution, not just existence of a growth trace. -/
theorem actual_run :
    run Reference.optimize input = (true,([true,true],([2],[(0,1),(0,0)]))) := by decide +kernel

theorem valid : RuntimeInputV9.Valid input := by
  constructor <;> norm_num [input,RuntimeInputV9.root,RuntimeInputV9.n,RuntimeInputV9.m,
    RuntimeInputV9.costs,RuntimeInputV9.prizes]

local notation "g" => RuntimeInputV9.typedGraph input valid
local notation "r" => RuntimeInputV9.typedRoot input valid
local notation "c" => RuntimeInputV9.typedCost input
local notation "π" => RuntimeInputV9.typedPrize input

theorem connected : Connected g := by
  unfold Connected
  decide +kernel

def u : Fin (RuntimeInputV9.n input) := ⟨1,by decide +kernel⟩
def e₀ : Fin (RuntimeInputV9.m input) := ⟨0,by decide +kernel⟩

theorem u_ne_root : u ≠ r := by decide +kernel

theorem value_eq (W : Finset (Fin (RuntimeInputV9.n input)))
    (n : Fin (RuntimeInputV9.m input) → ℕ) :
    value c π W n = 3*(n e₀ : ℚ) + if u ∈ W then 0 else 4 := by
  unfold value cost counts
  rw [show (univ : Finset (Fin (RuntimeInputV9.m input))) = {e₀} by decide +kernel,
    show (univ : Finset (Fin (RuntimeInputV9.n input))) = {r,u} by decide +kernel,
    sum_singleton, sum_pair u_ne_root.symm,
    show c e₀ = 3 by decide +kernel,
    show π r = 0 by decide +kernel,
    show π u = 4 by decide +kernel]
  simp

/-- The actual instance has optimum four, realized by the stay-put walk. -/
theorem optimum_value :
    (∃ W n, Walk g r r W n ∧ value c π W n = 4) ∧
    ∀ W n, Walk g r r W n → 4 ≤ value c π W n := by
  constructor
  · exact ⟨{r},0,Walk.stay _,by rw [value_eq]; simp [u_ne_root]⟩
  · intro W n hw
    rw [value_eq]
    by_cases h : u ∈ W
    · have hcut : (g).cut {u} = {e₀} := by decide +kernel
      have hp := hw.tour.feasible.hcut {u} (by simp [Ne.symm u_ne_root]) u (by simp)
      rw [hcut,mass,sum_singleton] at hp
      simp [ind,h,counts] at hp
      simp [h]
      have hh : (2 : ℚ) ≤ (n e₀ : ℚ) := by exact_mod_cast hp
      linarith
    · simp [h]

/-- The raw route above really is a walk of value six, hence has ratio 3/2.
The computation itself is checked by Lean's kernel, not native_decide. -/
theorem actual_tight :
    ∃ W n route, RuntimeStrictBudget.RouteOutput input valid (run Reference.optimize input) W n route ∧
      Walk g r r W n ∧ value c π W n = 3/2 * 4 := by
  obtain ⟨W,n,route,hout,hw,_,_⟩ := Reference.run_reference_spec input valid connected
  have ho := hout.obj_eq input valid
  rw [actual_run] at ho
  have hobj : RuntimeStrictBudget.obj input (true,([true,true],([2],[(0,1),(0,0)]))) = 6 := by decide +kernel
  rw [hobj] at ho
  exact ⟨W,n,route,hout,hw,by norm_num; exact ho.symm⟩

#print axioms actual_run
#print axioms connected
#print axioms optimum_value
#print axioms actual_tight
end PCTSP.RuntimeLPFree.TightExample
