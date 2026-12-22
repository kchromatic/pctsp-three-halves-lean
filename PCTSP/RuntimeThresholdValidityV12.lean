module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeRationalFeasCorrectV12
public import PCTSP.RuntimeThresholdSeparatorV12

@[expose] public section

/-! The integer threshold oracle meets the generic rational ellipsoid
separator contract, including the explicit zero-normal emptiness case. -/
namespace PCTSP.RuntimeRationalFeasV12
open Matrix Finset Model RuntimeGraphOps
open RationalEllipsoid (Vec)
open WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 1500000

theorem point_ofFn_eq {m : ℕ} (p : Point) (hp : p.2.length = m) :
    List.ofFn (interpretPoint m p) = RuntimeIntegerThreshold.decodePoint p := by
  apply List.ext_getElem
  · simp [RuntimeIntegerThreshold.decodePoint,hp]
  · intro i hi hj
    have hi' : i < p.2.length := by simpa [RuntimeIntegerThreshold.decodePoint] using hj
    simp only [RuntimeIntegerThreshold.decodePoint,List.getElem_ofFn,List.getElem_map]
    change (p.2.getD i 0 : ℚ)/p.1 = _
    rw [List.getD_eq_getElem _ _ hi']

theorem normal_ofFn_eq {m : ℕ} (h : RawVec) (hl : h.length = m) :
    List.ofFn (interpretVec m h) = h.map (fun (t : ℤ) => (t:ℚ)) := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hj
    have hi' : i < h.length := by simpa using hj
    simp only [List.getElem_ofFn,List.getElem_map]
    change (h.getD i 0 : ℚ) = _
    rw [List.getD_eq_getElem _ _ hi']

theorem interpret_zero_iff {m : ℕ} (h : RawVec) (hl : h.length = m) :
    interpretVec m h = 0 ↔ FrankTardos.rawNorm h = 0 := by
  rw [FrankTardos.rawNorm_eq]
  subst m
  constructor
  · intro hz
    apply Nat.eq_zero_of_le_zero
    apply FrankTardos.infNorm_le
    intro i
    have hh := congrFun hz i
    change (h.getD i 0 : ℚ) = 0 at hh
    have hi : h.getD i 0 = 0 := by exact_mod_cast hh
    change (h.getD i 0).natAbs ≤ 0
    rw [hi]; decide
  · intro hz
    funext i
    have hh := FrankTardos.coord_le_inf (FrankTardos.asVec h) i
    rw [hz] at hh
    have he : h.getD i 0 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
    change (h.getD i 0 : ℚ) = 0
    rw [he]; rfl

theorem dot_list {m : ℕ} (h : RawVec) (hl : h.length = m) (x : Vec m) :
    ratDot (h.map (fun (t : ℤ) => (t:ℚ))) (List.ofFn x) = dotProduct (interpretVec m h) x := by
  rw [← normal_ofFn_eq h hl]
  exact ratDot_values (Equiv.refl (Fin m)) (interpretVec m h) x

def thresholdSet {V E : Type} {m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (k : E ≃ Fin m) (T : Finset V) (U : Finset (Finset V))
    (l : E → ℚ) (w : Finset V → ℚ) (a : RuntimeDirection.Params) (j : ℕ) (x : Vec m) : Prop :=
  RuntimeIntegerThreshold.RawFeasible g k T U l w a j (List.ofFn x)

theorem thresholdSet_iff {V E : Type} {m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (k : E ≃ Fin m) (T : Finset V) (U : Finset (Finset V))
    (l : E → ℚ) (w : Finset V → ℚ) (a : RuntimeDirection.Params) (j : ℕ) (x : Vec m) :
    thresholdSet g k T U l w a j x ↔
      RuntimeIntegerThreshold.Feasible g T U l w a j (fun e => x (k e)) := by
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
    (j : ℕ) (hU : U.Nodup) (ht : Even T.card) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) :
    let a := RuntimeDirection.pack g v k T D U l w
    SeparatorValid RuntimeIntegerThreshold.separateInteger m (a,j)
      (thresholdSet g k T U.toFinset l w a j) := by
  dsimp only
  intro c hcS hc
  rcases RuntimeIntegerThreshold.separateInteger_spec g v k T D U l w j hU ht hw c hc with
    ⟨hnone,hmem⟩|⟨h,hh,hl,hcut⟩
  · rw [hnone]
    change thresholdSet _ _ _ _ _ _ _ _ _
    unfold thresholdSet
    rwa [point_ofFn_eq c hc]
  · rw [hh]
    have hcut' (x : Vec m)
        (hx : thresholdSet g k T U.toFinset l w (RuntimeDirection.pack g v k T D U l w) j x) :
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
    (l : E → ℚ) (w : Finset V → ℚ) (a : RuntimeDirection.Params) (j : ℕ)
    (x : Vec m) (hx : thresholdSet g k T U l w a j x) :
    ∀ i, 0 ≤ x i ∧ x i ≤ 2 := by
  obtain ⟨h0,h1,_⟩ := (thresholdSet_iff g k T U l w a j x).mp hx
  intro i
  exact ⟨by simpa using h0.1 (k.symm i),by simpa using h1 (k.symm i)⟩

theorem cubeRadius_le_radius (a : RuntimeDirection.Params) :
    RationalEllipsoid.cubeRadius (RuntimeIntegerThreshold.upperInt a) ≤ RuntimeIntegerThreshold.radius a := by
  have hp : (0:ℚ) < RuntimeIntegerThreshold.upperInt a := by exact_mod_cast RuntimeIntegerThreshold.upperInt_pos a
  unfold RationalEllipsoid.cubeRadius RuntimeIntegerThreshold.radius
  apply one_div_le_one_div_of_le (by positivity)
  linarith

theorem thresholdSet_cube
    {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (J : Finset E) (j : ℕ) (hJ : Join g T J) (hU : U.Nodup)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (hscore : (RuntimeDiscountedOptimize.costScale (RuntimeDirection.pack g v k T D U l w) : ℚ) *
      score g l U.toFinset w J ≤ j) :
    let a := RuntimeDirection.pack g v k T D U l w
    ∀ x : Vec m, (∀ i, |x i-(ind J (k.symm i)+RuntimeIntegerThreshold.radius a)| ≤
      RationalEllipsoid.cubeRadius (RuntimeIntegerThreshold.upperInt a)) →
      thresholdSet g k T U.toFinset l w a j x := by
  dsimp only
  intro x hx
  apply (thresholdSet_iff _ _ _ _ _ _ _ _ _).mpr
  apply RuntimeIntegerThreshold.cube_inside g v k T D U l w J j hJ hU hl hw hscore
  intro e
  have hh := (hx (k e)).trans (cubeRadius_le_radius _)
  simpa only [k.symm_apply_apply] using hh

#print axioms integerSeparator_valid
#print axioms thresholdSet_cube
end PCTSP.RuntimeRationalFeasV12
