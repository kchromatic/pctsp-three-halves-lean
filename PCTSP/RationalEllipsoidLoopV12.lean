module

public import PCTSP.RationalEllipsoidDetV12
public import PCTSP.RationalEllipsoidInitialV12

@[expose] public section

/-! Geometry correctness of a finite run. A failed test provides a nonzero
normal defining a central cut containing the protected set K. The proof only
uses the promise of a retained cube when deriving a contradiction to failure. -/
namespace PCTSP.RationalEllipsoid
open Matrix

/-- Abstract run invariant, assuming the run has experienced k genuine failed
tests. The sequence c, A may be supplied by a concrete executable run. -/
theorem failed_run_invariant {m : ℕ} (hm : 0 < m)
    (K : Vec m → Prop) (hbox : ∀ x, K x → ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (c : ℕ → Vec m) (A : ℕ → Mat m) (h : ℕ → Vec m) (k : ℕ)
    (hc0 : c 0 = 0) (hA0 : A 0 = initShape m)
    (hc : ∀ i < k, c (i+1) = center (eps m) (weight ((A i)ᵀ *ᵥ h i)) (c i) (A i))
    (hA : ∀ i < k, A (i+1) = shape (eps m) (weight ((A i)ᵀ *ᵥ h i)) (A i))
    (hnz : ∀ i < k, h i ≠ 0)
    (hcut : ∀ i < k, ∀ x, K x → dotProduct (h i) (x-c i) ≤ 0) :
    0 < (A k).det ∧ ∀ x, K x → ellipsoid (c k) (A k) x := by
  induction k with
  | zero =>
    rw [hc0,hA0]
    refine ⟨?_, fun x hx => initial_contains hm x (hbox x hx)⟩
    rw [initShape, det_smul, det_one, mul_one]
    positivity
  | succ k ih =>
    have hp := ih (fun i hi => hc i (by omega)) (fun i hi => hA i (by omega))
      (fun i hi => hnz i (by omega)) (fun i hi => hcut i (by omega))
    have hb := normal_nonzero (A k) (h k) hp.1.ne' (hnz k (by omega))
    have hw := weight_theta hm _ hb
    rw [hc k (by omega), hA k (by omega)]
    exact ⟨(detShape_contraction hm _ _ hw.1 hw.2 hp.1).1,
      fun x hx => cutContainment hm (A k) (c k) (h k) x hb (hp.2 x hx) (hcut k (by omega) x hx)⟩

/-- If all stopCount tests fail with valid separating normals, no promised
cube can have been contained in K. This theorem also proves positivity of
the determinant in the sequence, without assuming shape nonsingularity. -/
theorem failed_run_no_cube {m U : ℕ} (hm : 0 < m)
    (K : Vec m → Prop) (hbox : ∀ x, K x → ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (c : ℕ → Vec m) (A : ℕ → Mat m) (h : ℕ → Vec m)
    (hc0 : c 0 = 0) (hA0 : A 0 = initShape m)
    (hc : ∀ i < stopCount m U, c (i+1) = center (eps m) (weight ((A i)ᵀ *ᵥ h i)) (c i) (A i))
    (hA : ∀ i < stopCount m U, A (i+1) = shape (eps m) (weight ((A i)ᵀ *ᵥ h i)) (A i))
    (hnz : ∀ i < stopCount m U, h i ≠ 0)
    (hcut : ∀ i < stopCount m U, ∀ x, K x → dotProduct (h i) (x-c i) ≤ 0)
    (z : Vec m) :
    ¬ (∀ x : Vec m, (∀ i, |x i-z i| ≤ cubeRadius U) → K x) := by
  intro hcube
  have inv (k : ℕ) (hk : k ≤ stopCount m U) :=
    failed_run_invariant hm K hbox c A h k hc0 hA0
      (fun i hi => hc i (by omega)) (fun i hi => hA i (by omega))
      (fun i hi => hnz i (by omega)) (fun i hi => hcut i (by omega))
  let w (i : ℕ) := weight ((A i)ᵀ *ᵥ h i)
  have hw (i : ℕ) (hi : i < stopCount m U) :
      1/(m:ℚ)^2 ≤ theta (w i) ∧ theta (w i) ≤ 1 :=
    weight_theta hm _ (normal_nonzero (A i) (h i) (inv i (by omega)).1.ne' (hnz i hi))
  exact stopped_no_cube hm A w hA0 hA hw (c (stopCount m U)) z
    (fun x hx => (inv (stopCount m U) (le_refl _)).2 x (hcube x hx))

end PCTSP.RationalEllipsoid
