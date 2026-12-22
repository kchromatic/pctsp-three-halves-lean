module

public import PCTSP.RationalEllipsoidLoopV12
public import PCTSP.RuntimeRationalFeasLoopV12
public import PCTSP.RuntimeRationalFeasDecodeV12
public import PCTSP.RuntimeRationalFeasDirectionV12

@[expose] public section

/-! Correctness of the bounded raw feasibility iteration, parameterized by
separator correctness and the pair of executable quotient identities. -/
namespace PCTSP.RuntimeRationalFeasV12
open Matrix
open RationalEllipsoid (Vec Mat initShape ellipsoid eps weight center shape theta stopCount cubeRadius)
set_option maxHeartbeats 1500000

abbrev interpretPoint (m : ℕ) (p : Point) : Vec m := fun i => (p.2.getD i 0 : ℚ)/p.1
abbrev interpretMat (m : ℕ) (s : State) : Mat m := fun i j => (ent s.2 i j : ℚ)/s.1.1
abbrev interpretVec (m : ℕ) (h : RawVec) : Vec m := fun i => (h.getD i 0 : ℚ)

/-- Semantic validity of the separator, required on well-formed points only.
The zero row denotes explicit emptiness; nonzero rows contain all of K. -/
def SeparatorValid {α : Type} (sep : α × Point → Option RawVec)
    (m : ℕ) (p : α) (Kset : Vec m → Prop) : Prop :=
  ∀ c : Point, 0 < c.1 → c.2.length = m →
    match sep (p,c) with
    | none => Kset (interpretPoint m c)
    | some h => if FrankTardos.rawNorm h = 0 then ∀ x, ¬ Kset x
      else interpretVec m h ≠ 0 ∧ ∀ x, Kset x → dotProduct (interpretVec m h) (x-interpretPoint m c) ≤ 0

/-- The concrete integer update represents the two rational updates exactly. -/
def QuotientValid (m : ℕ) : Prop :=
  ∀ s : State, ∀ h : RawVec, WellFormed m s → (interpretMat m s).det ≠ 0 →
    interpretVec m h ≠ 0 →
    let A := interpretMat m s
    let c := interpretPoint m s.1
    let w := weight (Aᵀ *ᵥ interpretVec m h)
    interpretPoint m (rawStep m h s).1 = center (eps m) w c A ∧
    interpretMat m (rawStep m h s) = shape (eps m) w A

theorem quotient_valid {m : ℕ} (hm : 0 < m) : QuotientValid m := by
  intro s h hs hd hh
  have hb := RationalEllipsoid.normal_nonzero (interpretMat m s) (interpretVec m h) hd hh
  have he : decodeU m h s = weight ((interpretMat m s)ᵀ *ᵥ interpretVec m h) :=
    rawU_decoded_weight hm s.2 h s.1.1 hs.1 hb
  constructor
  · exact (decodeStep_center hm h s hs.1).trans (by rw [he]; rfl)
  · exact (decodeStep_shape hm h s hs.1).trans (by rw [he]; rfl)

theorem interpretInitPoint (m : ℕ) : interpretPoint m (rawInitial m).1 = 0 := by
  funext i
  change ((tab m (fun _ => 0)).getD i 0 : ℚ)/(1:ℚ) = 0
  rw [tab_get _ _ _ i.isLt]
  norm_num

theorem interpretInitMat (m : ℕ) : interpretMat m (rawInitial m) = initShape m := by
  ext i j
  change (ent (matTab m fun i j => if i = j then (2*m : ℕ) else 0) i j : ℚ)/(1:ℚ) = _
  rw [matTab_ent _ _ _ _ i.isLt j.isLt, div_one, initShape, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hij : (i.val = j.val) ↔ i = j := Fin.val_inj
  simp [hij]

theorem loop_zero_eq {α : Type} (sep : α × Point → Option RawVec) (m : ℕ) (p : α) :
    loop sep m 0 p = initial m := rfl

theorem loop_succ_eq {α : Type} (sep : α × Point → Option RawVec) (m k : ℕ) (p : α) :
    loop sep m (k+1) p = advance sep (m,p) (loop sep m k p) := by
  unfold loop
  rw [Function.iterate_succ_apply']

theorem loop_running_predecessor {α : Type} (sep : α × Point → Option RawVec)
    (m k : ℕ) (p : α) (hr : (loop sep m (k+1) p).1 = none) :
    (loop sep m k p).1 = none := by
  rw [loop_succ_eq] at hr
  cases hs : (loop sep m k p).1
  · rfl
  · simp [advance,hs] at hr

theorem loop_running_prefix {α : Type} (sep : α × Point → Option RawVec)
    (m k : ℕ) (p : α) (hr : (loop sep m k p).1 = none) :
    ∀ i ≤ k, (loop sep m i p).1 = none := by
  induction k with
  | zero => intro i hi; rw [show i = 0 by omega]; exact hr
  | succ k ih =>
    intro i hi
    by_cases h : i = k+1
    · simpa only [h] using hr
    · exact ih (loop_running_predecessor sep m k p hr) i (by omega)

theorem failed_at {α : Type} (sep : α × Point → Option RawVec)
    (m k : ℕ) (p : α) (hr : (loop sep m k p).1 = none)
    (hr' : (loop sep m (k+1) p).1 = none) :
    ∃ h, sep (p,(loop sep m k p).2.1) = some h ∧ FrankTardos.rawNorm h ≠ 0 ∧
      (loop sep m (k+1) p).2 = rawStep m h (loop sep m k p).2 := by
  rw [loop_succ_eq] at hr' ⊢
  cases ht : sep (p,(loop sep m k p).2.1) with
  | none => simp [advance,hr,ht] at hr'
  | some h =>
    by_cases hz : FrankTardos.rawNorm h = 0
    · simp [advance,hr,ht,hz] at hr'
    · exact ⟨h,rfl,hz,by simp [advance,hr,ht,hz]⟩

/-- Accepted center is feasible; explicit empty status is genuinely empty. -/
theorem loop_status_correct {α : Type} (sep : α × Point → Option RawVec)
    (m : ℕ) (hm : 0 < m) (p : α) (Kset : Vec m → Prop)
    (hsep : SeparatorValid sep m p Kset) :
    ∀ k, ((loop sep m k p).1 = some true → Kset (interpretPoint m (loop sep m k p).2.1)) ∧
    ((loop sep m k p).1 = some false → ∀ x, ¬ Kset x) := by
  intro k
  induction k with
  | zero => simp [loop_zero_eq,initial]
  | succ k ih =>
    let s := loop sep m k p
    have hw := loop_wf sep hm k p
    have hv := hsep s.2.1 hw.1 hw.2.1
    rw [loop_succ_eq]
    change ((advance sep (m,p) s).1 = some true → Kset (interpretPoint m (advance sep (m,p) s).2.1)) ∧
        ((advance sep (m,p) s).1 = some false → ∀ x, ¬ Kset x)
    change (s.1 = some true → Kset (interpretPoint m s.2.1)) ∧ (s.1 = some false → ∀ x, ¬ Kset x) at ih
    cases hs : s.1 with
    | some b =>
      simpa [advance, hs] using ih
    | none =>
      cases ht : sep (p,s.2.1) with
      | none => simpa [advance,hs,ht] using hv
      | some h =>
        by_cases hz : FrankTardos.rawNorm h = 0
        · simpa [advance,hs,ht,hz] using hv
        · simp [advance,hs,ht,hz]

theorem run_sound {α : Type} (sep : α × Point → Option RawVec)
    (m fuel : ℕ) (hm : 0 < m) (p : α) (Kset : Vec m → Prop)
    (hsep : SeparatorValid sep m p Kset) {pt : Point}
    (hs : run sep m fuel p = some pt) : Kset (interpretPoint m pt) := by
  dsimp only [run] at hs
  split at hs
  · have heq : (loop sep m fuel p).2.1 = pt := Option.some.inj hs
    rw [← heq]
    exact (loop_status_correct sep m hm p Kset hsep fuel).1 ‹_›
  · contradiction


theorem run_point_wf {α : Type} (sep : α × Point → Option RawVec)
    (m fuel : ℕ) (hm : 0 < m) (p : α) {pt : Point}
    (hs : run sep m fuel p = some pt) : 0 < pt.1 ∧ pt.2.length = m := by
  dsimp only [run] at hs
  split at hs
  · have heq : (loop sep m fuel p).2.1 = pt := Option.some.inj hs
    rw [← heq]
    exact ⟨(loop_wf sep hm fuel p).1, (loop_wf sep hm fuel p).2.1⟩
  · contradiction

/-- For sufficiently many tests, the actual raw loop returns a feasible point
whenever K contains the promised rational cube. -/
theorem run_complete_of_cube {α : Type} (sep : α × Point → Option RawVec)
    (m U fuel : ℕ) (hm : 0 < m) (hfuel : stopCount m U ≤ fuel)
    (p : α) (Kset : Vec m → Prop)
    (hbox : ∀ x, Kset x → ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (hsep : SeparatorValid sep m p Kset) (hquot : QuotientValid m)
    (z : Vec m)
    (hcube : ∀ x : Vec m, (∀ i, |x i-z i| ≤ cubeRadius U) → Kset x) :
    ∃ pt, run sep m fuel p = some pt := by
  let st (i : ℕ) := (loop sep m i p).2
  let c (i : ℕ) := interpretPoint m (st i).1
  let A (i : ℕ) := interpretMat m (st i)
  have hz : Kset z := by
    apply hcube
    intro i
    rw [sub_self, abs_zero]
    unfold cubeRadius
    positivity
  have hnfalse : (loop sep m fuel p).1 ≠ some false := by
    intro hn
    exact (loop_status_correct sep m hm p Kset hsep fuel).2 hn z hz
  cases hs : (loop sep m fuel p).1 with
  | some b =>
    cases b
    · exact False.elim (hnfalse hs)
    · exact ⟨(loop sep m fuel p).2.1,by simp [run,hs]⟩
  | none =>
    exfalso
    let row (i : ℕ) : RawVec := (sep (p,(st i).1)).getD []
    let h (i : ℕ) := interpretVec m (row i)
    have hfail (i : ℕ) (hi : i < stopCount m U) :
        st (i+1) = rawStep m (row i) (st i) ∧ h i ≠ 0 ∧
        ∀ x, Kset x → dotProduct (h i) (x-c i) ≤ 0 := by
      have hr := loop_running_prefix sep m fuel p hs
      obtain ⟨r, hr1, hr2, hr3⟩ := failed_at sep m i p (hr i (by omega)) (hr (i+1) (by omega))
      have heq : row i = r := by simp [row, st, hr1]
      have hw := loop_wf sep hm i p
      have hv := hsep (st i).1 hw.1 hw.2.1
      change sep (p,(st i).1) = some r at hr1
      rw [hr1] at hv
      simp only [hr2, ite_false] at hv
      refine ⟨?_,?_,?_⟩
      · simpa only [heq] using hr3
      · simpa only [h,heq] using hv.1
      · simpa only [h,c,heq] using hv.2
    have hc0 : c 0 = 0 := interpretInitPoint m
    have hA0 : A 0 = initShape m := interpretInitMat m
    have hp (k : ℕ) (hk : k ≤ stopCount m U) : 0 < (A k).det := by
      induction k with
      | zero => rw [hA0, initShape, Matrix.det_smul, Matrix.det_one, mul_one]; positivity
      | succ k ih =>
        have hp' := ih (by omega)
        have hfail' := hfail k (by omega)
        have hq := (hquot (st k) (row k) (loop_wf sep hm k p) hp'.ne' hfail'.2.1).2
        have hstep : A (k+1) = shape (eps m) (weight ((A k)ᵀ *ᵥ h k)) (A k) := by
          unfold A
          rw [hfail'.1]
          exact hq
        have hnormal := RationalEllipsoid.normal_nonzero (A k) (h k) hp'.ne' hfail'.2.1
        have hw := RationalEllipsoid.weight_theta hm _ hnormal
        rw [hstep]
        exact (RationalEllipsoid.detShape_contraction hm _ _ hw.1 hw.2 hp').1
    have hsteps (i : ℕ) (hi : i < stopCount m U) :
        c (i+1) = center (eps m) (weight ((A i)ᵀ *ᵥ h i)) (c i) (A i) ∧
        A (i+1) = shape (eps m) (weight ((A i)ᵀ *ᵥ h i)) (A i) := by
      have hfail' := hfail i hi
      have hq := hquot (st i) (row i) (loop_wf sep hm i p) (hp i (by omega)).ne' hfail'.2.1
      simpa only [c, A, h, hfail'.1] using hq
    exact RationalEllipsoid.failed_run_no_cube hm Kset hbox c A h hc0 hA0
      (fun i hi => (hsteps i hi).1) (fun i hi => (hsteps i hi).2)
      (fun i hi => (hfail i hi).2.1) (fun i hi => (hfail i hi).2.2) z hcube

end PCTSP.RuntimeRationalFeasV12
