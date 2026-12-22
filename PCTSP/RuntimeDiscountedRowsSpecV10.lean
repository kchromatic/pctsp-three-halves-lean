module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeDiscountedRowsV10

@[expose] public section

namespace PCTSP.RuntimeDiscountedSeparator
open Finset Model RuntimeGraphOps WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

section Vector
variable {A : Type} {n : ℕ} [DecidableEq A] [Fintype A] (k : A ≃ Fin n)

theorem unitVec_values (e : A) (q : ℚ) :
    unitVec n (k e).val q = values k (fun j => if j = e then q else 0) := by
  unfold unitVec
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨j,rfl⟩ := k.surjective i
  simp [← Fin.ext_iff]

theorem maskVec_values (S : Finset A) (q : ℚ) :
    maskVec (mask k S) q = values k (fun j => if j ∈ S then q else 0) := by
  simp [maskVec,mask,values,RuntimeActiveData.costList,List.map_ofFn,Function.comp_def]

theorem zeroVec_values : List.replicate n (0:ℚ) = values k (fun _ => 0) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [values,RuntimeActiveData.costList]

theorem dot_unit (e : A) (q : ℚ) (z : A → ℚ) :
    ratDot (unitVec n (k e).val q) (values k z) = q * z e := by
  rw [unitVec_values k e q,ratDot_values]
  simp [cost,ite_mul]

theorem dot_mask (S : Finset A) (q : ℚ) (z : A → ℚ) :
    ratDot (maskVec (mask k S) q) (values k z) = q * mass z S := by
  rw [maskVec_values,ratDot_values]
  simp [cost,ite_mul,mass,mul_sum]

theorem dot_zero (z : A → ℚ) :
    ratDot (List.replicate n 0) (values k z) = 0 := by
  rw [zeroVec_values k,ratDot_values]
  simp [cost]

end Vector

section Semantics
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
variable (z : E → ℚ) (s : Finset V → ℚ) (b : ℚ)
local notation "p" => pack g v k T D U l w z s b
local notation "point" => (values k z,U.map s)

theorem map_slacks : U.map s = values (Equiv.refl (Fin U.length)) (fun i => s U[i]) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [values,RuntimeActiveData.costList]

theorem dot_slack_unit (i : Fin U.length) (q : ℚ) :
    ratDot (unitVec U.length i.val q) (values (Equiv.refl (Fin U.length)) (fun i => s U[i])) =
      q * s U[i] :=
  dot_unit (Equiv.refl (Fin U.length)) i q (fun i => s U[i])

theorem boxLower_accept (e : E) :
    accepts (linearRow p (.inl ((false,false),(k e).val,[]))) point ↔ 0 ≤ z e := by
  simp only [linearRow,Sum.elim_inl,boxOddRow,graph_pack,regions_pack,netPack_length,List.length_map,
    Bool.false_eq_true,ite_false,accepts, dot_unit, map_slacks U s, dot_zero]
  constructor <;> intro h <;> linarith

theorem boxUpper_accept (e : E) :
    accepts (linearRow p (.inl ((false,true),(k e).val,[]))) point ↔ z e ≤ 1 := by
  simp only [linearRow,Sum.elim_inl,boxOddRow,graph_pack,regions_pack,netPack_length,List.length_map,
    Bool.false_eq_true,ite_false,ite_true,accepts, dot_unit, map_slacks U s, dot_zero]
  constructor <;> intro h <;> linarith

theorem odd_accept (S : Finset V) :
    accepts (linearRow p (.inl ((true,false),0,mask v S))) point ↔ 1 ≤ mass z (g.cut S) := by
  simp only [linearRow,Sum.elim_inl,boxOddRow,graph_pack,regions_pack,List.length_map,
    ite_true,accepts,cutMask_mask,dot_mask,map_slacks U s,dot_zero]
  constructor <;> intro h <;> linarith

theorem slackLower_accept (i : Fin U.length) :
    accepts (linearRow p (.inr (1,i.val))) point ↔ 0 ≤ s U[i] := by
  simp only [linearRow,Sum.elim_inr,explicitRow,graph_pack,regions_pack,netPack_length,List.length_map,
    ite_true,accepts,dot_zero,map_slacks U s]
  rw [dot_slack_unit U s i]
  constructor <;> intro h <;> linarith

theorem slackUpper_accept (i : Fin U.length) :
    accepts (linearRow p (.inr (2,i.val))) point ↔ s U[i] ≤ Fintype.card E := by
  simp only [linearRow,Sum.elim_inr,explicitRow,graph_pack,regions_pack,netPack_length,List.length_map,
    OfNat.ofNat_ne_one,ite_false,ite_true,accepts,dot_zero,map_slacks U s,Fintype.card_congr k,Fintype.card_fin]
  rw [dot_slack_unit U s i]
  constructor <;> intro h <;> linarith

theorem slackCut_accept (i : Fin U.length) :
    accepts (linearRow p (.inr (3,i.val))) point ↔ mass z (g.cut U[i])-2 ≤ s U[i] := by
  have hi : i.val < (U.map (mask v)).length := by simp
  simp only [linearRow,Sum.elim_inr,explicitRow,graph_pack,regions_pack,netPack_length,List.length_map,
    show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,ite_false,ite_true,accepts,
    List.getD_eq_getElem _ _ hi,List.getElem_map,cutMask_mask,dot_mask,map_slacks U s]
  rw [dot_slack_unit U s i]
  change 1 * mass z (g.cut U[i]) + (-1) * s U[i] ≤ 2 ↔ mass z (g.cut U[i])-2 ≤ s U[i]
  constructor <;> intro h <;> linarith

theorem objective_accept (hU : U.Nodup) :
    accepts (linearRow p (.inr (4,0))) point ↔ EpigraphV6.val l U.toFinset w z s ≤ b := by
  have h := objective_pack g v k T D U l w z s b hU
  simp [objective] at h
  simp [linearRow,explicitRow,accepts,h]

theorem linearRow_lengths (r : Row) :
    (linearRow p r).1.1.length = m ∧ (linearRow p r).1.2.length = U.length := by
  cases r with
  | inl r =>
    simp [linearRow,boxOddRow,unitVec,maskVec]
    split <;> simp
  | inr r =>
    by_cases h₁ : r.1 = 1 <;> by_cases h₂ : r.1 = 2 <;> by_cases h₃ : r.1 = 3 <;>
      simp [linearRow,explicitRow,unitVec,maskVec,h₁,h₂,h₃]

theorem linearRow_repoint (z' : E → ℚ) (s' : Finset V → ℚ) (r : Row) :
    linearRow p r = linearRow (pack g v k T D U l w z' s' b) r := by
  cases r <;> rfl

/-- Full rational strong separation: a returned coefficient row holds
at every feasible epigraph point below the objective threshold, and
fails at the queried point. The no-row case is exact feasibility. -/
theorem separateLinear_spec (hU : U.Nodup) (ht : Even T.card) :
    (separateLinear p = none ∧ EpigraphV6.Feasible g T U.toFinset z s ∧ EpigraphV6.val l U.toFinset w z s ≤ b) ∨
    (∃ row, separateLinear p = some row ∧ ¬ accepts row point ∧
      ∀ z' s', EpigraphV6.Feasible g T U.toFinset z' s' → EpigraphV6.val l U.toFinset w z' s' ≤ b →
        accepts row (values k z', U.map s')) := by
  rcases separate_spec g v k T D U l w z s b hU ht with h|h|h|h|h|h|h|h
  · left
    exact ⟨by simp [separateLinear,h.1],h.2⟩
  · obtain ⟨e,hr,he⟩ := h
    right
    refine ⟨_,by simp [separateLinear,hr],fun hh => (not_le_of_gt he) ((boxLower_accept g v k T D U l w z s b e).mp hh),?_⟩
    intro z' s' hf hb
    rw [linearRow_repoint g v k T D U l w z s b z' s']
    exact (boxLower_accept g v k T D U l w z' s' b e).mpr (hf.1.1 e).1
  · obtain ⟨e,hr,he⟩ := h
    right
    refine ⟨_,by simp [separateLinear,hr],fun hh => (not_le_of_gt he) ((boxUpper_accept g v k T D U l w z s b e).mp hh),?_⟩
    intro z' s' hf hb
    rw [linearRow_repoint g v k T D U l w z s b z' s']
    exact (boxUpper_accept g v k T D U l w z' s' b e).mpr (hf.1.1 e).2
  · obtain ⟨S,hr,ho,hc⟩ := h
    right
    refine ⟨_,by simp [separateLinear,hr],fun hh => (not_le_of_gt hc) ((odd_accept g v k T D U l w z s b S).mp hh),?_⟩
    intro z' s' hf hb
    rw [linearRow_repoint g v k T D U l w z s b z' s']
    exact (odd_accept g v k T D U l w z' s' b S).mpr (hf.1.2 S ho)
  · obtain ⟨i,hr,he⟩ := h
    right
    refine ⟨_,by simp [separateLinear,hr],fun hh => (not_le_of_gt he) ((slackLower_accept g v k T D U l w z s b i).mp hh),?_⟩
    intro z' s' hf hb
    rw [linearRow_repoint g v k T D U l w z s b z' s']
    exact (slackLower_accept g v k T D U l w z' s' b i).mpr (hf.2 U[i] (List.mem_toFinset.mpr (List.getElem_mem i.isLt))).1
  · obtain ⟨i,hr,he⟩ := h
    right
    refine ⟨_,by simp [separateLinear,hr],fun hh => (not_le_of_gt he) ((slackUpper_accept g v k T D U l w z s b i).mp hh),?_⟩
    intro z' s' hf hb
    rw [linearRow_repoint g v k T D U l w z s b z' s']
    exact (slackUpper_accept g v k T D U l w z' s' b i).mpr (hf.2 U[i] (List.mem_toFinset.mpr (List.getElem_mem i.isLt))).2.1
  · obtain ⟨i,hr,he⟩ := h
    right
    refine ⟨linearRow p (.inr (3,i.val)),by simp [separateLinear,hr],?_ ,?_⟩
    · intro hh
      have hh' := (slackCut_accept g v k T D U l w z s b i).mp hh
      exact (not_le_of_gt he) hh'
    · intro z' s' hf hb
      rw [linearRow_repoint g v k T D U l w z s b z' s']
      exact (slackCut_accept g v k T D U l w z' s' b i).mpr (hf.2 U[i] (List.mem_toFinset.mpr (List.getElem_mem i.isLt))).2.2
  · obtain ⟨hr,he⟩ := h
    right
    refine ⟨_,by simp [separateLinear,hr],fun hh => (not_le_of_gt he) ((objective_accept g v k T D U l w z s b hU).mp hh),?_⟩
    intro z' s' hf hb
    rw [linearRow_repoint g v k T D U l w z s b z' s']
    exact (objective_accept g v k T D U l w z' s' b hU).mpr hb

end Semantics

#print axioms separateLinear_spec
end PCTSP.RuntimeDiscountedSeparator
