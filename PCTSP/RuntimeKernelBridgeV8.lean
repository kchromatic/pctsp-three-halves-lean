module

public import PCTSP.RuntimeKernelV8
public import PCTSP.ActiveJoinV8

@[expose] public section

/-! Typed integration: map the active odd-cut/box rows to the
concrete signed matrix of the native kernel routine. This requires
only a given enumeration of the edge labels. -/
namespace PCTSP.RuntimeKernel
open Finset PCTSP.Model ActiveJoin
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {T : Finset V} {m : ℕ}

def coeff (g : Graph V E) (r : Row T E) (e : E) : ℤ :=
  match r with
  | .lower i => if e = i then 1 else 0
  | .upper i => if e = i then -1 else 0
  | .cut S _ => if e ∈ g.cut S then 1 else 0

theorem coeff_bound (r : Row T E) (e : E) : (coeff g r e).natAbs ≤ 1 := by
  cases r <;> simp only [coeff] <;> split <;> norm_num

theorem eval_coeff (r : Row T E) (v : E → ℤ) :
    eval g (0,v) r = ∑ e, coeff g r e * v e := by
  cases r with
  | lower e =>
    simp [eval,coeff,ite_mul]
  | upper e =>
    simp [eval,coeff,ite_mul]
  | cut S hs =>
    simp [eval,coeff,ite_mul]

def rows (g : Graph V E) (lab : Fin m ≃ E) (rs : List (Row T E)) : Input :=
  (m,rs.map fun r => List.ofFn fun i => coeff g r (lab i))

def typedKernel (g : Graph V E) (lab : Fin m ≃ E) (rs : List (Row T E)) (e : E) : ℤ :=
  (tangent (rows g lab rs)).getD (lab.symm e).val 0

theorem rows_length (lab : Fin m ≃ E) (rs : List (Row T E)) :
    (rows g lab rs).2.length = rs.length := by simp [rows]

theorem rows_rect (lab : Fin m ≃ E) (rs : List (Row T E)) :
    ∀ row ∈ (rows g lab rs).2, row.length = m := by
  intro row h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  simp

theorem rows_small (lab : Fin m ≃ E) (rs : List (Row T E)) :
    ∀ row ∈ (rows g lab rs).2, ∀ e ∈ row, e.natAbs ≤ 1 := by
  intro row h e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  exact coeff_bound r (lab i)

theorem rows_entry (lab : Fin m ≃ E) (rs : List (Row T E)) (i : Fin rs.length) (j : Fin m) :
    ((rows g lab rs).2[i.val]'(by simp [rows])).getD j.val 0 = coeff g rs[i.val] (lab j) := by
  simp [rows,j.isLt]

/-- Fixed width, chosen using a universal kernel-output bound. -/
def lossBound (K : WTAP.Frontier.Active.KernelBound) (m : ℕ) :=
  max 1 m * 2^width K m

def lossWidth (K : WTAP.Frontier.Active.KernelBound) (m : ℕ) :=
  width K m + m

theorem lossBound_pos (K : WTAP.Frontier.Active.KernelBound) (m : ℕ) :
    0 < lossBound K m := by unfold lossBound; positivity

theorem lossBound_width (K : WTAP.Frontier.Active.KernelBound) (m : ℕ) :
    lossBound K m ≤ 2^lossWidth K m := by
  have hh : max 1 m ≤ 2^m := by
    refine max_le (Nat.one_le_pow _ _ (by decide)) ?_
    exact Nat.lt_two_pow_self.le
  unfold lossBound lossWidth
  calc
    _ ≤ 2^m*2^width K m := Nat.mul_le_mul_right _ hh
    _ = _ := by rw [← pow_add,Nat.add_comm]

/-- Nonzero and annihilating direction with uniform polynomial width,
discharging the mathematical active-face algorithm's entire Kernel
contract using the concrete native tangent function. -/
theorem typed_kernel_spec (K : WTAP.Frontier.Active.KernelBound) (lab : Fin m ≃ E) :
    Kernel g T (lossBound K m) (typedKernel g lab) := by
  have hm : Fintype.card E = m := by simpa using (Fintype.card_congr lab).symm
  intro rs hrs
  let p := rows g lab rs
  have hlen : p.2.length < p.1 := by simp [p,rows,← hm,hrs]
  obtain ⟨⟨j,hj⟩,hz⟩ := tangent_spec p hlen
  change Fin m at j
  have hb (e : E) : (typedKernel g lab rs e).natAbs ≤ 2^width K m :=
    tangent_bounded K p hlen.le (rows_rect lab rs) (rows_small lab rs) (lab.symm e)
  refine ⟨⟨lab j,?_⟩,?_,?_⟩
  · change (tangent p).getD (lab.symm (lab j)).val 0 ≠ 0
    rw [lab.symm_apply_apply]
    exact hj
  · intro r hr
    obtain ⟨i,hi,hir⟩ := List.mem_iff_getElem.mp hr
    let j : Fin rs.length := ⟨i,hi⟩
    have hh := hz ⟨i,by simp [p,rows,hi]⟩
    rw [eval_coeff,← lab.sum_comp]
    convert hh using 1
    apply sum_congr rfl
    intro k _
    rw [show (p.2[i]'(by simp [p,rows,hi])).getD k.val 0 = coeff g r (lab k) from by
      simpa [p,j,hir] using rows_entry lab rs j k,typedKernel,lab.symm_apply_apply]
  · intro r
    have he : (eval g (0,typedKernel g lab rs) r).natAbs ≤ lossBound K m := by
      rw [eval_coeff]
      refine (Int.natAbs_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : E, (2^width K m) := by
          apply sum_le_sum
          intro e _
          rw [Int.natAbs_mul]
          simpa using Nat.mul_le_mul (coeff_bound r e) (hb e)
        _ = m * 2^width K m := by simp [hm]
        _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)
    omega

end PCTSP.RuntimeKernel

#print axioms PCTSP.RuntimeKernel.typed_kernel_spec
