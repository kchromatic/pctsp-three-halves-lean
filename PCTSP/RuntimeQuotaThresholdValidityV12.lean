module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeThresholdValidityV12
public import PCTSP.RuntimeQuotaThresholdSeparatorV12

@[expose] public section

namespace PCTSP.RuntimeQuotaThresholdV12
open Matrix Finset Model RuntimeGraphOps
open RationalEllipsoid (Vec)
open WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeRationalFeasV12 (Point RawVec SeparatorValid interpretPoint interpretVec point_ofFn_eq normal_ofFn_eq interpret_zero_iff dot_list cubeRadius_le_radius)
set_option maxHeartbeats 1500000
def thresholdSet {V E : Type} {m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (k : E ≃ Fin m) (T : Finset V) (U : Finset (Finset V))
    (l : E → ℚ) (w : Finset V → ℚ) (Q : Finset V → ℕ) (a : RuntimeDirection.Params) (j : ℕ) (x : Vec m) : Prop :=
  RawFeasible g k T U l w Q a j (List.ofFn x)

theorem thresholdSet_iff {V E : Type} {m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (k : E ≃ Fin m) (T : Finset V) (U : Finset (Finset V))
    (l : E → ℚ) (w : Finset V → ℚ) (Q : Finset V → ℕ) (a : RuntimeDirection.Params) (j : ℕ) (x : Vec m) :
    thresholdSet g k T U l w Q a j x ↔
      Feasible g T U l w Q a j (fun e => x (k e)) := by
  constructor
  · rintro ⟨z,hz,hf⟩
    have he : (fun e => x (k e)) = z := by
      funext e
      have hh := congrArg (fun q : List ℚ => q.getD (k e).val 0) hz
      rwa [RuntimeGraphOps.values_get,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn] at hh
    rwa [he]
  · intro hx
    refine ⟨fun e => x (k e),?_,hx⟩
    simp [values,RuntimeActiveData.costList]

theorem integerSeparator_valid
    {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (Q : Finset V → ℕ) (j : ℕ) (hU : U.Nodup) (ht : Even T.card) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) :
    let a := RuntimeDirection.pack g v k T D U l w
    SeparatorValid separateInteger m ((a,U.map (fun C => (Q C:ℚ))),j)
      (thresholdSet g k T U.toFinset l w Q a j) := by
  dsimp only
  intro c hcS hc
  rcases separateInteger_spec g v k T D U l w Q j hU ht hw c hc with
    ⟨hnone,hmem⟩|⟨h,hh,hl,hcut⟩
  · rw [hnone]
    change thresholdSet _ _ _ _ _ _ _ _ _ _
    unfold thresholdSet
    rwa [point_ofFn_eq c hc]
  · rw [hh]
    have hcut' (x : Vec m)
        (hx : thresholdSet g k T U.toFinset l w Q (RuntimeDirection.pack g v k T D U l w) j x) :
        dotProduct (interpretVec m h) x < dotProduct (interpretVec m h) (interpretPoint m c) := by
      have he := hcut (List.ofFn x) hx
      rwa [← point_ofFn_eq c hc,dot_list h hl,dot_list h hl] at he
    by_cases hn : FrankTardos.rawNorm h = 0
    · simp only [ite_eq_left hn]
      intro x hx
      have he := hcut' x hx
      rw [(interpret_zero_iff h hl).mpr hn] at he
      simp at he
    · simp only [ite_eq_right hn]
      refine ⟨fun hz => hn ((interpret_zero_iff h hl).mp hz),?_⟩
      intro x hx
      have he := hcut' x hx
      rw [dotProduct_sub]
      linarith



theorem thresholdSet_box {V E : Type} {m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (k : E ≃ Fin m) (T : Finset V) (U : Finset (Finset V))
    (l : E → ℚ) (w : Finset V → ℚ) (Q : Finset V → ℕ) (a : RuntimeDirection.Params) (j : ℕ)
    (x : Vec m) (hx : thresholdSet g k T U l w Q a j x) :
    ∀ i, 0 ≤ x i ∧ x i ≤ 2 := by
  obtain ⟨h0,h1,_⟩ := (thresholdSet_iff g k T U l w Q a j x).mp hx
  intro i
  exact ⟨by simpa using h0.1 (k.symm i),by simpa using h1 (k.symm i)⟩

theorem thresholdSet_cube
    {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (Q : Finset V → ℕ) (J : Finset E) (j : ℕ) (hJ : Join g T J) (hU : U.Nodup)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (hscore : (RuntimeDiscountedOptimize.costScale (RuntimeDirection.pack g v k T D U l w) : ℚ) *
      Quota.energy g l U.toFinset w (fun C => Q C) (ind J) ≤ j) :
    let a := RuntimeDirection.pack g v k T D U l w
    ∀ x : Vec m, (∀ i, |x i-(ind J (k.symm i)+RuntimeIntegerThreshold.radius a)| ≤
      RationalEllipsoid.cubeRadius (RuntimeIntegerThreshold.upperInt a)) →
      thresholdSet g k T U.toFinset l w Q a j x := by
  dsimp only
  intro x hx
  apply (thresholdSet_iff _ _ _ _ _ _ _ _ _ _).mpr
  apply cube_inside g v k T D U l w Q J j hJ hU hl hw hscore
  intro e
  have hh := (hx (k e)).trans (cubeRadius_le_radius _)
  simpa only [k.symm_apply_apply] using hh

#print axioms integerSeparator_valid
#print axioms thresholdSet_cube
end PCTSP.RuntimeQuotaThresholdV12
