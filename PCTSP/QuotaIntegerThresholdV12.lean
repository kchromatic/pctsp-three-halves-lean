module

public import PCTSP.IntegerThresholdV12
public import PCTSP.RuntimeQuotaLatticeV11

@[expose] public section

/-! Half-margin thresholds for region-dependent positive even monotone quotas. -/
namespace PCTSP.RuntimeQuotaThresholdV12
open Finset Model RuntimeGraphOps
open RuntimeDiscountedOptimize (costScale costScale_pos quotaEnergy_on_grid)
open RuntimeIntegerThreshold (Params upperInt threshold bound upperInt_pos radius_pos radius_le scaled_bound_lt bound_pack values_surj)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

section Typed
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {n m : ℕ}
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
variable (Q : Finset V → ℕ)
local notation "a" => RuntimeDirection.pack g v k T D U l w

def Feasible (g : Graph V E) (T : Finset V) (U : Finset (Finset V)) (l : E → ℚ)
    (w : Finset V → ℚ) (Q : Finset V → ℕ) (params : Params) (j : ℕ) (z : E → ℚ) : Prop :=
  EJ.Feas g T z ∧ (∀ e, z e ≤ 2) ∧ Quota.energy g l U w (fun C => Q C) z ≤ threshold params j

def RawFeasible (g : Graph V E) (k : E ≃ Fin m) (T : Finset V) (U : Finset (Finset V))
    (l : E → ℚ) (w : Finset V → ℚ) (Q : Finset V → ℕ) (params : Params) (j : ℕ) (q : List ℚ) : Prop :=
  ∃ z, q = values k z ∧ Feasible g T U l w Q params j z

theorem score_le_bound (J : Finset E) (hU : U.Nodup) (hl : ∀ e, 0 ≤ l e)
    (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) : Quota.energy g l U.toFinset w (fun C => Q C) (ind J) ≤ bound a := by
  rw [bound_pack g v k T D U l w hU,Quota.energy,cost_ind]
  apply add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun e _ _ => hl e))
  rw [mul_comm,Finset.sum_mul]
  apply sum_le_sum
  intro C hC
  apply mul_le_mul_of_nonneg_left _ (hw C hC)
  rw [mass_ind]
  apply max_le
  · have hc : ((J ∩ g.cut C).card : ℚ) ≤ Fintype.card E := by exact_mod_cast card_le_univ _
    linarith [Nat.cast_nonneg (α:=ℚ) (Q C)]
  · positivity

/-- All integral edge-set scores lie strictly below the exclusive native bound. -/
theorem best_index_lt_upper (J : Finset E) (hU : U.Nodup)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) :
    ∃ j : ℕ, j < upperInt a ∧ (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => Q C) (ind J) = j := by
  obtain ⟨j,hj⟩ := quotaEnergy_on_grid g v k T D U l w Q J hl hw
  refine ⟨j,?_,hj⟩
  have h := (mul_le_mul_of_nonneg_left (score_le_bound g v k T D U l w Q J hU hl hw)
    (Nat.cast_nonneg (costScale a))).trans_lt (scaled_bound_lt a)
  rw [hj] at h
  exact_mod_cast h

/-- Energy bound for every nonnegative coordinate increment of size at most δ. -/
theorem energy_increment {z p : E → ℚ} {δ : ℚ} (hδ : 0 ≤ δ)
    (hU : U.Nodup) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (hp : ∀ e, p e ≤ z e + δ) :
    Quota.energy g l U.toFinset w (fun C => Q C) p ≤
      Quota.energy g l U.toFinset w (fun C => Q C) z + δ * bound a := by
  have hcost : cost l p ≤ cost l z + δ * ∑ e, l e := by
    rw [cost,cost,mul_comm δ,Finset.sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hp e) (hl e)
  have hm (C : Finset V) :
      mass p (g.cut C) ≤ mass z (g.cut C) + δ * (Fintype.card E : ℚ) := by
    unfold mass
    calc
      _ ≤ ∑ e ∈ g.cut C, (z e + δ) := sum_le_sum fun e _ => hp e
      _ = (∑ e ∈ g.cut C,z e) + δ * ((g.cut C).card : ℚ) := by simp [sum_add_distrib,mul_comm]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (show ((g.cut C).card : ℚ) ≤ Fintype.card E by exact_mod_cast (card_le_univ (g.cut C))) hδ)
  have hx (C : Finset V) :
      max (mass p (g.cut C) - Q C) 0 ≤
        max (mass z (g.cut C) - Q C) 0 + δ * (Fintype.card E : ℚ) := by
    apply max_le
    · linarith [hm C,le_max_left (mass z (g.cut C)- Q C) 0]
    · exact add_nonneg (le_max_right _ _) (mul_nonneg hδ (Nat.cast_nonneg _))
  have hs : (∑ C ∈ U.toFinset,w C * max (mass p (g.cut C)- Q C) 0) ≤
      (∑ C ∈ U.toFinset,w C * max (mass z (g.cut C)- Q C) 0) +
        (δ * (Fintype.card E : ℚ)) * ∑ C ∈ U.toFinset,w C := by
    rw [mul_comm (δ * _),Finset.sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro C hC
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hx C) (hw C hC)
  rw [bound_pack g v k T D U l w hU,Quota.energy,Quota.energy]
  nlinarith only [hcost,hs]

/-- Every join of scaled score at most j yields the promised full cube,
centered at its indicator plus the scalar radius. -/
theorem cube_inside (J : Finset E) (j : ℕ) (hj : Join g T J)
    (hU : U.Nodup) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (hscore : (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => Q C) (ind J) ≤ j)
    (z : E → ℚ) (hz : ∀ e, |z e - (ind J e + RuntimeIntegerThreshold.radius a)| ≤ RuntimeIntegerThreshold.radius a) :
    Feasible g T U.toFinset l w Q a j z := by
  have hr := radius_pos a
  have hrl := radius_le a
  have hlow (e : E) : ind J e ≤ z e := by
    have := (abs_le.mp (hz e)).1
    linarith
  have hhigh (e : E) : z e ≤ ind J e + 2 * RuntimeIntegerThreshold.radius a := by
    have := (abs_le.mp (hz e)).2
    linarith
  have had := Interpolation.admissible_ind hj
  refine ⟨⟨fun e => (had.1 e).1.trans (hlow e),fun S ho => ?_⟩,fun e => ?_,?_⟩
  · exact (had.2 S ho).trans (sum_le_sum fun e _ => hlow e)
  · linarith [hhigh e,(had.1 e).2]
  · have he := energy_increment g v k T D U l w Q (show 0 ≤ 2 * RuntimeIntegerThreshold.radius a by positivity)
      hU hl hw hhigh
    have hD : (0:ℚ) < costScale a := by exact_mod_cast costScale_pos a
    have hcap : (costScale a : ℚ) * ((2 * RuntimeIntegerThreshold.radius a) * bound a) ≤ 1/2 := by
      have hh := mul_le_mul_of_nonneg_left (scaled_bound_lt a).le (show 0 ≤ 2 * RuntimeIntegerThreshold.radius a by positivity)
      have hmul : 2 * RuntimeIntegerThreshold.radius a * (upperInt a : ℚ) = 1/2 := by
        unfold RuntimeIntegerThreshold.radius
        have hne : (upperInt a : ℚ) ≠ 0 := by exact_mod_cast (upperInt_pos a).ne'
        field_simp <;> norm_num
      rw [hmul] at hh
      calc
        _ = 2 * RuntimeIntegerThreshold.radius a * (costScale a * bound a) := by ring
        _ ≤ _ := hh
    unfold threshold
    apply (le_div_iff₀ hD).2
    change Quota.energy g l U.toFinset w (fun C => Q C) z * (costScale a : ℚ) ≤ _
    have hb := mul_le_mul_of_nonneg_left he hD.le
    change (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => Q C) z ≤
      (costScale a : ℚ) * (Quota.energy g l U.toFinset w (fun C => Q C) (ind J) + (2 * RuntimeIntegerThreshold.radius a) * bound a) at hb
    rw [mul_add] at hb
    nlinarith only [hb,hscore,hcap]

/-- Any feasible threshold point rounds to a join on the integral score grid
below j+1/2, hence at most j. -/
theorem point_to_join (j : ℕ)
    (lam : ∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U.toFinset, Disjoint T C) (hf : Contraction.FreeInterior g U.toFinset l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (mono : ∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, C ⊆ A → Q A ≤ Q C)
    (hp : ∀ C ∈ U.toFinset, 0 < Q C) (hev : ∀ C ∈ U.toFinset, Even (Q C))
    {z : E → ℚ} (hz : Feasible g T U.toFinset l w Q a j z) :
    ∃ J, Join g T J ∧
      (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => Q C) (ind J) ≤ j := by
  obtain ⟨J,hJ,hcomp⟩ := RuntimeQuotaSeparator.integral_minimum g T U.toFinset l w Q lam ht hf hl hw mono hp hev ⟨z,hz.1⟩
  obtain ⟨i,hi⟩ := quotaEnergy_on_grid g v k T D U l w Q J hl hw
  refine ⟨J,hJ,?_⟩
  have hp := (hcomp z hz.1).trans hz.2.2
  have hD : (0:ℚ) < costScale a := by exact_mod_cast costScale_pos a
  unfold threshold at hp
  have hp' := (le_div_iff₀ hD).1 hp
  rw [mul_comm,hi] at hp'
  rw [hi]
  by_contra! h
  have hin : j < i := by exact_mod_cast h
  have hsucc : ((j+1 : ℕ) : ℚ) ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
  push_cast at hsucc
  linarith

/-- Exact yes/no equivalence (not just one implication). -/
theorem exists_equiv (j : ℕ)
    (lam : ∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U.toFinset, Disjoint T C) (hf : Contraction.FreeInterior g U.toFinset l)
    (hU : U.Nodup) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (mono : ∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, C ⊆ A → Q A ≤ Q C)
    (hp : ∀ C ∈ U.toFinset, 0 < Q C) (hev : ∀ C ∈ U.toFinset, Even (Q C)) :
    (∃ q, RawFeasible g k T U.toFinset l w Q a j q) ↔
      ∃ J, Join g T J ∧ (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => Q C) (ind J) ≤ j := by
  constructor
  · rintro ⟨q,z,rfl,hz⟩
    obtain ⟨J,hJ,hs⟩ := point_to_join g v k T D U l w Q j lam ht hf hl hw mono hp hev hz
    exact ⟨J,hJ,hs⟩
  · rintro ⟨J,hJ,hs⟩
    let z := fun e => ind J e + RuntimeIntegerThreshold.radius a
    refine ⟨values k z,z,rfl,cube_inside g v k T D U l w Q J j hJ hU hl hw hs z ?_⟩
    intro e
    simpa [z] using (radius_pos a).le

end Typed
#print axioms exists_equiv
#print axioms cube_inside
end PCTSP.RuntimeQuotaThresholdV12
