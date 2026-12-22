module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeOracleEpigraphV11

@[expose] public section

/-! Integer score thresholds of the exact discounted join: thick box formulation. -/
namespace PCTSP.RuntimeIntegerThreshold
open Finset Model RuntimeGraphOps RuntimeDiscountedOptimize
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

abbrev Params := RuntimeDirection.Params
abbrev paramsEnc := RuntimeDirection.paramsEnc

/-- U from the appendix, prior to scaling. -/
def bound (a : Params) : ℚ := (weights a).1.sum + (a.2.1.2.length : ℚ) * (weights a).2.sum

/-- One plus the integral upper score bound (the exclusive index bound). -/
def upperInt (a : Params) : ℕ := (Rat.floor ((costScale a : ℚ) * bound a)).toNat + 1

def radius (a : Params) : ℚ := 1 / (4 * (upperInt a : ℚ))

def threshold (a : Params) (j : ℕ) : ℚ := ((j : ℚ) + 1/2) / (costScale a : ℚ)

theorem bound_time : ComputableInPolyTime bound paramsEnc encRat := by
  have m := (rat_natCast.comp unary_to_binary).comp dims_time.fst'
  exact rat_add' (rat_sum.comp weights_time.fst') (rat_mul' m (rat_sum.comp weights_time.snd'))

theorem upperInt_time : ComputableInPolyTime upperInt paramsEnc encNat :=
  binary_add' (intBin_toNat.comp (rat_floor.comp (rat_mul'
    (rat_natCast.comp costScale_time) bound_time))) (const 1)

theorem radius_time : ComputableInPolyTime radius paramsEnc encRat :=
  rat_div' (const 1) (rat_mul' (const 4) (rat_natCast.comp upperInt_time))

theorem threshold_time : ComputableInPolyTime (fun p : Params × ℕ => threshold p.1 p.2)
    (encProd paramsEnc encNat) encRat :=
  rat_div' (rat_add' (rat_natCast.comp (snd _ _)) (const (1/2:ℚ))) (rat_natCast.comp (costScale_time.comp (fst _ _)))

theorem upperInt_pos (a : Params) : 0 < upperInt a := by
  unfold upperInt
  omega

theorem radius_pos (a : Params) : 0 < radius a := by
  have h : (0:ℚ) < upperInt a := by exact_mod_cast upperInt_pos a
  unfold radius
  positivity

theorem radius_le (a : Params) : radius a ≤ 1/4 := by
  have h : (1:ℚ) ≤ upperInt a := by exact_mod_cast upperInt_pos a
  unfold radius
  apply (div_le_iff₀ (by positivity : 0 < 4 * (upperInt a : ℚ))).2
  linarith

theorem scaled_bound_lt (a : Params) : (costScale a : ℚ) * bound a < upperInt a := by
  have h := Int.lt_floor_add_one ((costScale a : ℚ) * bound a)
  have hc : (Rat.floor ((costScale a : ℚ) * bound a) : ℚ) ≤
      ((Rat.floor ((costScale a : ℚ) * bound a)).toNat : ℚ) := by
    exact_mod_cast Int.self_le_toNat _
  unfold upperInt
  push_cast
  change (costScale a : ℚ) * bound a < (Rat.floor ((costScale a : ℚ) * bound a) : ℚ) + 1 at h
  linarith

section Typed
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {n m : ℕ}
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "a" => RuntimeDirection.pack g v k T D U l w

def Feasible (g : Graph V E) (T : Finset V) (U : Finset (Finset V)) (l : E → ℚ)
    (w : Finset V → ℚ) (params : Params) (j : ℕ) (z : E → ℚ) : Prop :=
  EJ.Feas g T z ∧ (∀ e, z e ≤ 2) ∧ Interpolation.energy g l U w z ≤ threshold params j

def RawFeasible (g : Graph V E) (k : E ≃ Fin m) (T : Finset V) (U : Finset (Finset V))
    (l : E → ℚ) (w : Finset V → ℚ) (params : Params) (j : ℕ) (q : List ℚ) : Prop :=
  ∃ z, q = values k z ∧ Feasible g T U l w params j z

theorem values_surj {q : List ℚ} (hq : q.length = m) : ∃ z : E → ℚ, q = values k z := by
  refine ⟨fun e => q.getD (k e).val 0,?_⟩
  apply List.ext_getElem
  · simpa using hq
  · intro i hi hj
    simp only [values,RuntimeActiveData.costList,List.getElem_ofFn,Function.comp_apply,k.apply_symm_apply]
    rw [List.getD_eq_getElem _ _ hi]

theorem bound_pack (hU : U.Nodup) :
    bound a = ∑ e, l e + (Fintype.card E : ℚ) * ∑ C ∈ U.toFinset, w C := by
  rw [bound,weights_pack,RuntimeDirection.sum_regions U w hU, Fintype.card_congr k,Fintype.card_fin]
  simp [RuntimeDirection.pack,values,RuntimeActiveData.costList,List.sum_ofFn,Equiv.sum_comp k.symm]

theorem score_le_bound (J : Finset E) (hU : U.Nodup) (hl : ∀ e, 0 ≤ l e)
    (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) : score g l U.toFinset w J ≤ bound a := by
  rw [bound_pack g v k T D U l w hU,score,cost_ind]
  apply add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun e _ _ => hl e))
  rw [mul_comm,Finset.sum_mul]
  apply sum_le_sum
  intro C hC
  apply mul_le_mul_of_nonneg_left _ (hw C hC)
  rw [mass_ind]
  apply max_le
  · have hc : ((J ∩ g.cut C).card : ℚ) ≤ Fintype.card E := by exact_mod_cast card_le_univ _
    linarith
  · positivity

/-- All integral edge-set scores lie strictly below the exclusive native bound. -/
theorem best_index_lt_upper (J : Finset E) (hU : U.Nodup)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) :
    ∃ j : ℕ, j < upperInt a ∧ (costScale a : ℚ) * score g l U.toFinset w J = j := by
  obtain ⟨j,hj⟩ := score_on_grid g v k T D U l w J hl hw
  refine ⟨j,?_,hj⟩
  have h := (mul_le_mul_of_nonneg_left (score_le_bound g v k T D U l w J hU hl hw)
    (Nat.cast_nonneg (costScale a))).trans_lt (scaled_bound_lt a)
  rw [hj] at h
  exact_mod_cast h

/-- Energy bound for every nonnegative coordinate increment of size at most δ. -/
theorem energy_increment {z p : E → ℚ} {δ : ℚ} (hδ : 0 ≤ δ)
    (hU : U.Nodup) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (hp : ∀ e, p e ≤ z e + δ) :
    Interpolation.energy g l U.toFinset w p ≤
      Interpolation.energy g l U.toFinset w z + δ * bound a := by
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
      max (mass p (g.cut C) - 2) 0 ≤
        max (mass z (g.cut C) - 2) 0 + δ * (Fintype.card E : ℚ) := by
    apply max_le
    · linarith [hm C,le_max_left (mass z (g.cut C)-2) 0]
    · exact add_nonneg (le_max_right _ _) (mul_nonneg hδ (Nat.cast_nonneg _))
  have hs : (∑ C ∈ U.toFinset,w C * max (mass p (g.cut C)-2) 0) ≤
      (∑ C ∈ U.toFinset,w C * max (mass z (g.cut C)-2) 0) +
        (δ * (Fintype.card E : ℚ)) * ∑ C ∈ U.toFinset,w C := by
    rw [mul_comm (δ * _),Finset.sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro C hC
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hx C) (hw C hC)
  rw [bound_pack g v k T D U l w hU,Interpolation.energy,Interpolation.energy]
  nlinarith only [hcost,hs]

/-- Every join of scaled score at most j yields the promised full cube,
centered at its indicator plus the scalar radius. -/
theorem cube_inside (J : Finset E) (j : ℕ) (hj : Join g T J)
    (hU : U.Nodup) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (hscore : (costScale a : ℚ) * score g l U.toFinset w J ≤ j)
    (z : E → ℚ) (hz : ∀ e, |z e - (ind J e + radius a)| ≤ radius a) :
    Feasible g T U.toFinset l w a j z := by
  have hr := radius_pos a
  have hrl := radius_le a
  have hlow (e : E) : ind J e ≤ z e := by
    have := (abs_le.mp (hz e)).1
    linarith
  have hhigh (e : E) : z e ≤ ind J e + 2 * radius a := by
    have := (abs_le.mp (hz e)).2
    linarith
  have had := Interpolation.admissible_ind hj
  refine ⟨⟨fun e => (had.1 e).1.trans (hlow e),fun S ho => ?_⟩,fun e => ?_,?_⟩
  · exact (had.2 S ho).trans (sum_le_sum fun e _ => hlow e)
  · linarith [hhigh e,(had.1 e).2]
  · have he := energy_increment g v k T D U l w (show 0 ≤ 2 * radius a by positivity)
      hU hl hw hhigh
    have hD : (0:ℚ) < costScale a := by exact_mod_cast costScale_pos a
    have hcap : (costScale a : ℚ) * ((2 * radius a) * bound a) ≤ 1/2 := by
      have hh := mul_le_mul_of_nonneg_left (scaled_bound_lt a).le (show 0 ≤ 2 * radius a by positivity)
      have hmul : 2 * radius a * (upperInt a : ℚ) = 1/2 := by
        unfold radius
        have hne : (upperInt a : ℚ) ≠ 0 := by exact_mod_cast (upperInt_pos a).ne'
        field_simp <;> norm_num
      rw [hmul] at hh
      calc
        _ = 2 * radius a * (costScale a * bound a) := by ring
        _ ≤ _ := hh
    unfold threshold
    apply (le_div_iff₀ hD).2
    change Interpolation.energy g l U.toFinset w z * (costScale a : ℚ) ≤ _
    have hb := mul_le_mul_of_nonneg_left he hD.le
    change (costScale a : ℚ) * Interpolation.energy g l U.toFinset w z ≤
      (costScale a : ℚ) * (score g l U.toFinset w J + (2 * radius a) * bound a) at hb
    rw [mul_add] at hb
    nlinarith only [hb,hscore,hcap]

/-- Any feasible threshold point rounds to a join on the integral score grid
below j+1/2, hence at most j. -/
theorem point_to_join (j : ℕ)
    (lam : ∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U.toFinset, Disjoint T C) (hf : Contraction.FreeInterior g U.toFinset l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    {z : E → ℚ} (hz : Feasible g T U.toFinset l w a j z) :
    ∃ J, Best g T l U.toFinset w J ∧ Minimal g T J ∧
      (costScale a : ℚ) * score g l U.toFinset w J ≤ j := by
  obtain ⟨J,hJ,hmin,hcomp⟩ := TwinStep.uniform lam ht hf hl hw hz.1
  obtain ⟨i,hi⟩ := score_on_grid g v k T D U l w J hl hw
  refine ⟨J,hJ,hmin,?_⟩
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
    (hU : U.Nodup) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) :
    (∃ q, RawFeasible g k T U.toFinset l w a j q) ↔
      ∃ J, Join g T J ∧ (costScale a : ℚ) * score g l U.toFinset w J ≤ j := by
  constructor
  · rintro ⟨q,z,rfl,hz⟩
    obtain ⟨J,hJ,_,hs⟩ := point_to_join g v k T D U l w j lam ht hf hl hw hz
    exact ⟨J,hJ.1,hs⟩
  · rintro ⟨J,hJ,hs⟩
    let z := fun e => ind J e + radius a
    refine ⟨values k z,z,rfl,cube_inside g v k T D U l w J j hJ hU hl hw hs z ?_⟩
    intro e
    simpa [z] using (radius_pos a).le

end Typed
#print axioms exists_equiv
#print axioms cube_inside
#print axioms upperInt_time
end PCTSP.RuntimeIntegerThreshold
