module

public import PCTSP.RuntimeQuotaThresholdValidityV12
public import PCTSP.RuntimeThresholdNativeV12

@[expose] public section

/-! Native quota threshold decision and witness extraction. Only the
separator changes; the rational feasibility loop is shared with the
two-passage case. -/
namespace PCTSP.RuntimeQuotaThresholdV12
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
open RuntimeRationalFeasV12 (dim fuel interpretPoint interpretVec SeparatorValid Point RawVec)
open RuntimeIntegerThreshold (upperInt upperInt_time)
open RuntimeDiscountedOptimize (costScale costScale_pos)
open RationalEllipsoid (Vec)
open Matrix
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def search (p : QParams × ℕ) : Option Point :=
  RuntimeRationalFeasV12.run separateInteger (dim p.1.1) (fuel p.1.1) p

def solve (p : QParams × ℕ) : Bool × List ℚ :=
  let ans := search p
  (ans.isSome, RuntimeIntegerThreshold.decodePoint (ans.getD (1,[])))

theorem search_time : ComputableInPolyTime search (encProd qParamsEnc encNat)
    (encOption RuntimeRationalFeasV12.pointEnc) := by
  let f : ComputableInPolyTime (fun x : (ℕ × ℕ) × (QParams × ℕ) =>
    RuntimeRationalFeasV12.run separateInteger x.1.1 x.1.2 x.2)
    (RuntimeRationalFeasV12.runInputEnc (encProd qParamsEnc encNat))
    (encOption RuntimeRationalFeasV12.pointEnc) :=
    RuntimeRationalFeasV12.run_time (encProd qParamsEnc encNat) separateInteger_time
  let z := id' (encIn := encProd qParamsEnc encNat)
  have g : ComputableInPolyTime (fun p : QParams × ℕ => ((dim p.1.1,fuel p.1.1),p))
    (encProd qParamsEnc encNat) (RuntimeRationalFeasV12.runInputEnc (encProd qParamsEnc encNat)) :=
    ((RuntimeRationalFeasV12.dim_time.comp z.fst'.fst').prod (RuntimeRationalFeasV12.fuel_time.comp z.fst'.fst')).prod z
  exact (f.comp g).of_enc_eq (by intro p; rfl)

theorem solve_time : ComputableInPolyTime solve (encProd qParamsEnc encNat)
    RuntimeHalfMarginV12.feasEnc :=
  (optionIsSome search_time).prod
    (RuntimeIntegerThreshold.decodePoint_time.comp (optionGetDWithInput search_time (const (1,[]))))

private theorem run_sound_all {α : Type} (sep : α × Point → Option RawVec)
    (m k : ℕ) (hk : 0 < k) (p : α) (Kset : Vec m → Prop)
    (hsep : SeparatorValid sep m p Kset) {pt : Point}
    (hs : RuntimeRationalFeasV12.run sep m k p = some pt) :
    Kset (interpretPoint m pt) ∧ pt.2.length = m := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    exact ⟨RuntimeRationalFeasV12.run_zero_sound sep k hk p Kset hsep hs,
      (RuntimeRationalFeasV12.run_zero_point_wf sep k hk p Kset hsep hs).2⟩
  · exact ⟨RuntimeRationalFeasV12.run_sound sep m k hm p Kset hsep hs,
      (RuntimeRationalFeasV12.run_point_wf sep m k hm p hs).2⟩

private theorem run_complete_all {α : Type} (sep : α × Point → Option RawVec)
    (m U k : ℕ) (hk : 0 < k) (hcount : RationalEllipsoid.stopCount m U ≤ k)
    (p : α) (Kset : Vec m → Prop)
    (hbox : ∀ x, Kset x → ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (hsep : SeparatorValid sep m p Kset) (z : Vec m)
    (hcube : ∀ x : Vec m, (∀ i, |x i-z i| ≤ RationalEllipsoid.cubeRadius U) → Kset x) :
    ∃ pt, RuntimeRationalFeasV12.run sep m k p = some pt := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    exact RuntimeRationalFeasV12.run_zero_complete sep k hk p Kset hsep ⟨0,hcube 0 (fun i => Fin.elim0 i)⟩
  · exact RuntimeRationalFeasV12.run_complete_of_cube sep m U k hm hcount p Kset hbox hsep
      (RuntimeRationalFeasV12.quotient_valid hm) z hcube

section Typed
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
variable (Q : Finset V → ℕ)
local notation "a" => RuntimeDirection.pack g v k T D U l w
local notation "params" => (a,U.map (fun C => (Q C:ℚ)))


theorem dim_pack : dim a = m := by
  change (netPack g v k).2.length = m
  exact netPack_length _ _ _

theorem search_sound (j : ℕ) (hU : U.Nodup) (ht : Even T.card)
    (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) {pt : Point}
    (hs : search (params,j) = some pt) :
    RawFeasible g k T U.toFinset l w Q a j (RuntimeIntegerThreshold.decodePoint pt) := by
  have hr : RuntimeRationalFeasV12.run separateInteger m (fuel a) (params,j) = some pt := by
    simpa [search,dim_pack g v k T D U l w] using hs
  have hsep := integerSeparator_valid g v k T D U l w Q j hU ht hw
  have hh := run_sound_all separateInteger m (fuel a) (RuntimeRationalFeasV12.fuel_pos a) (params,j) _ hsep hr
  have hf := hh.1
  unfold thresholdSet at hf
  rwa [RuntimeRationalFeasV12.point_ofFn_eq pt hh.2] at hf

theorem search_complete (J : Finset E) (j : ℕ) (hJ : Join g T J)
    (hU : U.Nodup) (ht : Even T.card)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (hscore : (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => Q C) (ind J) ≤ j) :
    ∃ pt, search (params,j) = some pt := by
  simp only [search,dim_pack g v k T D U l w]
  have hsep := integerSeparator_valid g v k T D U l w Q j hU ht hw
  have hcube := thresholdSet_cube g v k T D U l w Q J j hJ hU hl hw hscore
  have hfuel : RationalEllipsoid.stopCount m (upperInt a) ≤ fuel a := by
    simpa [dim_pack g v k T D U l w] using RuntimeRationalFeasV12.fuel_ge_stopCount a
  exact run_complete_all separateInteger m (upperInt a) (fuel a) (RuntimeRationalFeasV12.fuel_pos a) hfuel
    (params,j) _ (thresholdSet_box g k T U.toFinset l w Q a j) hsep
    (fun i => ind J (k.symm i)+RuntimeIntegerThreshold.radius a) hcube

end Typed

section Correct
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
variable (Q : Finset V → ℕ)
local notation "a" => RuntimeDirection.pack g v k T D U l w
local notation "params" => (a,U.map (fun C => (Q C:ℚ)))

/-- Certified decision and witness interface for supported quotas. The
positive even monotone assumptions are used only for the integral
meaning of a yes decision. Strong separation and completeness hold
for the whole rational threshold set independently. -/
theorem solve_correct (ht : Even T.card)
    (lam : ∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hdis : ∀ C ∈ U.toFinset, Disjoint T C) (hf : Contraction.FreeInterior g U.toFinset l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (mono : ∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, C ⊆ A → Q A ≤ Q C)
    (hp : ∀ C ∈ U.toFinset, 0 < Q C) (hev : ∀ C ∈ U.toFinset, Even (Q C))
    (hU : U.Nodup) :
    (∀ J : Finset E, Join g T J → (costScale a : ℚ) *
      Quota.energy g l U.toFinset w (fun C => Q C) (ind J) < upperInt a) ∧
    (∀ j, (solve (params,j)).1 = true ↔ ∃ J : Finset E, Join g T J ∧
      (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => Q C) (ind J) ≤ j) ∧
    (∀ j, (solve (params,j)).1 = true → ∃ z : E → ℚ, (solve (params,j)).2 = values k z ∧
      EJ.Feas g T z ∧ (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => Q C) z ≤ (j:ℚ)+1/2) := by
  have hD : (0:ℚ) < costScale a := by exact_mod_cast costScale_pos a
  refine ⟨?_,?_,?_⟩
  · intro J hJ
    obtain ⟨i,hi,he⟩ := best_index_lt_upper g v k T D U l w Q J hU hl hw
    rw [he]
    exact_mod_cast hi
  · intro j
    constructor
    · intro hy
      cases hs : search (params,j) with
      | none => simp [solve,hs] at hy
      | some pt =>
        obtain ⟨z,hq,hz⟩ := search_sound g v k T D U l w Q j hU ht hw hs
        exact point_to_join g v k T D U l w Q j lam hdis hf hl hw mono hp hev hz
    · rintro ⟨J,hJ,hscore⟩
      obtain ⟨pt,hpt⟩ := search_complete g v k T D U l w Q J j hJ hU ht hl hw hscore
      simp [solve,hpt]
  · intro j hy
    cases hs : search (params,j) with
    | none => simp [solve,hs] at hy
    | some pt =>
      obtain ⟨z,hq,hz⟩ := search_sound g v k T D U l w Q j hU ht hw hs
      refine ⟨z,?_,hz.1,?_⟩
      · change (solve (params,j)).2 = _
        simp [solve,hs,hq]
      · have hb := (le_div_iff₀ hD).mp hz.2.2
        rw [mul_comm] at hb
        exact hb
end Correct

#print axioms search_time
#print axioms search_sound
#print axioms search_complete
#print axioms solve_correct
end PCTSP.RuntimeQuotaThresholdV12
