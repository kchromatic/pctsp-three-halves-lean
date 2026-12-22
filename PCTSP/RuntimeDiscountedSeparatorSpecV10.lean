module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeDiscountedSeparatorV10

@[expose] public section

namespace PCTSP.RuntimeDiscountedSeparator
open Finset Model RuntimeGraphOps WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
variable (z : E → ℚ) (s : Finset V → ℚ) (b : ℚ)

def pack : Input := (RuntimeDirection.pack g v k T D U l w, ((values k z,U.map s),b))
local notation "p" => pack g v k T D U l w z s b

@[simp] theorem graph_pack : graph p = netPack g v k := rfl
@[simp] theorem lengths_pack : lengths p = values k l := rfl
@[simp] theorem tolls_pack : tolls p = U.map w := rfl
@[simp] theorem regions_pack : regions p = U.map (mask v) := rfl
@[simp] theorem edgePoint_pack : edgePoint p = values k z := rfl
@[simp] theorem slackPoint_pack : slackPoint p = U.map s := rfl
@[simp] theorem threshold_pack : threshold p = b := rfl

theorem objective_pack (hU : U.Nodup) : objective p = EpigraphV6.val l U.toFinset w z s := by
  have hlist : ∀ f : Finset V → ℚ, U.map f = values (Equiv.refl (Fin U.length)) (fun i => f U[i]) := by
    intro f
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [RuntimeGraphOps.values,RuntimeActiveData.costList]
  rw [objective,lengths_pack,edgePoint_pack,tolls_pack,slackPoint_pack,ratDot_values]
  have he : ratMulVec (U.map w) (U.map s) = U.map (fun C => w C * s C) := by
    rw [hlist w,hlist s,ratMulVec_values]
    exact (hlist (fun C => w C * s C)).symm
  rw [ratDot,he,RuntimeDirection.sum_regions U _ hU]
  rfl

theorem cutAt_pack (i : ℕ) (hi : i < U.length) : cutAt p i = mass z (g.cut U[i]) := by
  rw [cutAt,graph_pack,regions_pack,edgePoint_pack,List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,cutMass_mask]

theorem regionKind_pack (i : ℕ) (hi : i < U.length) :
    regionKind p i = (if s U[i] < 0 then 1 else if (Fintype.card E : ℚ) < s U[i] then 2
      else if s U[i] < mass z (g.cut U[i])-2 then 3 else 0) := by
  have hlen : i < (U.map s).length := by simpa using hi
  simp only [regionKind,slackPoint_pack,graph_pack,netPack_length,List.getD_eq_getElem _ _ hlen,List.getElem_map,
    cutAt_pack g v k T D U l w z s b i hi,Fintype.card_congr k,Fintype.card_fin]

theorem oddInput_pack (ht : Even T.card) : oddInput p = RuntimeOddCut.pack g T ht v k
    ((WTAP.Frontier.scale (values k z) : ℤ),fun e => (RuntimeActiveData.clearCosts (values k z)).getD (k e).val 0) := by
  unfold oddInput RuntimeOddCut.pack
  change ((netPack g v k,mask v T),((WTAP.Frontier.scale (values k z) : ℤ),RuntimeActiveData.clearCosts (values k z))) = _
  rw [netPack_encode g v k T ht]
  congr 2
  apply List.ext_getElem
  · simp [RuntimeActiveData.clearCosts,WTAP.Frontier.Active.clear]
  · intro j hj hj'
    simp only [List.getElem_ofFn,Function.comp_apply,k.apply_symm_apply]
    rw [List.getD_eq_getElem _ _ hj]

theorem checkOdd_spec (ht : Even T.card) :
  (checkOdd p = none ∧ Interpolation.admissible g T z) ∨
    (∃ e, checkOdd p = some ((false,false),(k e).val,[]) ∧ z e < 0) ∨
    (∃ e, checkOdd p = some ((false,true),(k e).val,[]) ∧ 1 < z e) ∨
    (∃ S, checkOdd p = some ((true,false),0,mask v S) ∧ oddCut T S ∧ mass z (g.cut S) < 1) := by
  let d := WTAP.Frontier.scale (values k z)
  let a := fun e => (RuntimeActiveData.clearCosts (values k z)).getD (k e).val 0
  have hd : (0:ℚ) < d := by exact_mod_cast (WTAP.Frontier.scale_spec (values k z)).1
  have ha (e : E) : (a e : ℚ) = (d : ℚ) * z e := by
    simp only [a,RuntimeActiveData.clearCosts,WTAP.Frontier.Active.clear_get,values_get,d]
  have hs (S : Finset V) : ((∑ e ∈ g.cut S,a e : ℤ) : ℚ) = (d:ℚ) * mass z (g.cut S) := by
    push_cast
    simp [ha,mass,mul_sum]
  unfold checkOdd
  rw [oddInput_pack g v k T D U l w z s b ht]
  rcases RuntimeOddCut.separate_spec g T ht v k ((d:ℤ),a) with h|h|h|h
  · obtain ⟨hr,hbox,hcut⟩ := h
    left
    refine ⟨hr,⟨fun e => ⟨?_,?_⟩,fun S hS => ?_⟩⟩
    · have hq : (0:ℚ) ≤ a e := by exact_mod_cast (hbox e).1
      rw [ha] at hq
      exact nonneg_of_mul_nonneg_right hq hd
    · have hq : (a e : ℚ) ≤ d := by exact_mod_cast (hbox e).2
      rw [ha] at hq
      nlinarith only [hq,hd]
    · have hq : (d:ℚ) ≤ ((∑ e ∈ g.cut S,a e : ℤ):ℚ) := by exact_mod_cast hcut S hS
      rw [hs] at hq
      nlinarith only [hq,hd]
  · obtain ⟨e,hr,he⟩ := h
    right; left
    have hq : (a e : ℚ) < 0 := by exact_mod_cast he
    rw [ha] at hq
    exact ⟨e,hr,by nlinarith only [hq,hd]⟩
  · obtain ⟨e,hr,he⟩ := h
    right; right; left
    have hq : (d:ℚ) < a e := by exact_mod_cast he
    rw [ha] at hq
    exact ⟨e,hr,by nlinarith only [hq,hd]⟩
  · obtain ⟨S,hr,ho,hbad⟩ := h
    right; right; right
    have hq : ((∑ e ∈ g.cut S,a e : ℤ):ℚ) < d := by exact_mod_cast hbad
    rw [hs] at hq
    exact ⟨S,hr,ho,by nlinarith only [hq,hd]⟩


/-- The actual explicit row scan either certifies all region and objective
constraints, or identifies a genuinely violated row. -/
theorem checkExplicit_spec (hU : U.Nodup) :
  (checkExplicit p = none ∧ (∀ C ∈ U.toFinset, 0 ≤ s C ∧ s C ≤ Fintype.card E ∧ mass z (g.cut C)-2 ≤ s C) ∧
      EpigraphV6.val l U.toFinset w z s ≤ b) ∨
    (∃ i : Fin U.length, checkExplicit p = some (.inr (1,i.val)) ∧ s U[i] < 0) ∨
    (∃ i : Fin U.length, checkExplicit p = some (.inr (2,i.val)) ∧ (Fintype.card E:ℚ) < s U[i]) ∨
    (∃ i : Fin U.length, checkExplicit p = some (.inr (3,i.val)) ∧ s U[i] < mass z (g.cut U[i])-2) ∨
    (checkExplicit p = some (.inr (4,0)) ∧ b < EpigraphV6.val l U.toFinset w z s) := by
  cases hf : findRegion p with
  | none =>
    by_cases h : b < EpigraphV6.val l U.toFinset w z s
    · right; right; right; right
      exact ⟨by simp [checkExplicit,hf,objective_pack g v k T D U l w z s b hU,h],h⟩
    · left
      refine ⟨by simp [checkExplicit,hf,objective_pack g v k T D U l w z s b hU,h],?_,le_of_not_gt h⟩
      intro C hC
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hC)
      have hn := List.find?_eq_none.mp hf i (by simp [regions_pack,hi])
      have he : regionKind p i = 0 := by simpa using hn
      rw [regionKind_pack g v k T D U l w z s b i hi] at he
      by_cases h₁ : s U[i] < 0
      · simp [h₁] at he
      · by_cases h₂ : (Fintype.card E:ℚ) < s U[i]
        · simp [h₁,h₂] at he
        · by_cases h₃ : s U[i] < mass z (g.cut U[i])-2
          · simp [h₁,h₂,h₃] at he
          · exact ⟨le_of_not_gt h₁,le_of_not_gt h₂,le_of_not_gt h₃⟩
  | some i =>
    have hi : i < U.length := by simpa [regions_pack] using List.mem_of_find?_eq_some hf
    have hb := List.find?_some hf
    have hn : regionKind p i ≠ 0 := by simpa using hb
    have hr := regionKind_pack g v k T D U l w z s b i hi
    by_cases h₁ : s U[i] < 0
    · right; left
      refine ⟨⟨i,hi⟩,?_,h₁⟩
      simp [checkExplicit,hf,hr,h₁]
    · by_cases h₂ : (Fintype.card E:ℚ) < s U[i]
      · right; right; left
        refine ⟨⟨i,hi⟩,?_,h₂⟩
        simp [checkExplicit,hf,hr,h₁,h₂]
      · by_cases h₃ : s U[i] < mass z (g.cut U[i])-2
        · right; right; right; left
          refine ⟨⟨i,hi⟩,?_,h₃⟩
          simp [checkExplicit,hf,hr,h₁,h₂,h₃]
        · exact False.elim (hn (by simp [hr,h₁,h₂,h₃]))

/-- Every violation code corresponds to an actual inequality of the
bounded epigraph with objective upper bound. `none` is exact feasibility. -/
theorem separate_spec (hU : U.Nodup) (ht : Even T.card) :
  (separate p = none ∧ EpigraphV6.Feasible g T U.toFinset z s ∧ EpigraphV6.val l U.toFinset w z s ≤ b) ∨
    (∃ e, separate p = some (.inl ((false,false),(k e).val,[])) ∧ z e < 0) ∨
    (∃ e, separate p = some (.inl ((false,true),(k e).val,[])) ∧ 1 < z e) ∨
    (∃ S, separate p = some (.inl ((true,false),0,mask v S)) ∧ oddCut T S ∧ mass z (g.cut S) < 1) ∨
    (∃ i : Fin U.length, separate p = some (.inr (1,i.val)) ∧ s U[i] < 0) ∨
    (∃ i : Fin U.length, separate p = some (.inr (2,i.val)) ∧ (Fintype.card E:ℚ) < s U[i]) ∨
    (∃ i : Fin U.length, separate p = some (.inr (3,i.val)) ∧ s U[i] < mass z (g.cut U[i])-2) ∨
    (separate p = some (.inr (4,0)) ∧ b < EpigraphV6.val l U.toFinset w z s) := by
  rcases checkOdd_spec g v k T D U l w z s b ht with ⟨h0,hv⟩|⟨e,hr,he⟩|⟨e,hr,he⟩|⟨S,hr,ho,hc⟩
  · simp only [separate,h0]
    rcases checkExplicit_spec g v k T D U l w z s b hU with ⟨hr,hs,hb⟩|⟨i,hr,h⟩|⟨i,hr,h⟩|⟨i,hr,h⟩|⟨hr,h⟩
    · exact Or.inl ⟨hr,⟨hv,hs⟩,hb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hr,h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hr,h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hr,h⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr,h⟩))))))
  · right; left; exact ⟨e,by simp [separate,hr],he⟩
  · right; right; left; exact ⟨e,by simp [separate,hr],he⟩
  · right; right; right; left; exact ⟨S,by simp [separate,hr],ho,hc⟩

#print axioms separate_spec
end PCTSP.RuntimeDiscountedSeparator
