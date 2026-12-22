module

public import PCTSP.RuntimeRationalFeasCorrectV12
public import PCTSP.RuntimeRationalFeasFuelV12

@[expose] public section

namespace PCTSP.RuntimeRationalFeasV12
open RationalEllipsoid (Vec)

/-- There is a unique zero-dimensional rational vector. -/
theorem vec_zero_unique (x : Vec 0) : x = 0 := by
  funext i
  exact Fin.elim0 i

theorem fuel_zero_dim (a : Params) (ha : dim a = 0) : fuel a = 1 := by
  simp [fuel,ha,RationalEllipsoid.shrinkBlock]

/-- The state is absorbing once a genuine success or emptiness flag is set. -/
theorem loop_fixed_from_one {α : Type} (sep : α × Point → Option RawVec)
    (m : ℕ) (p : α) (h : (loop sep m 1 p).1.isSome = true) (k : ℕ) (hk : 0<k) :
    loop sep m k p = loop sep m 1 p := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k; rfl
    · rw [loop_succ_eq, ih (by omega)]
      unfold advance
      simp [h]

/-- In dimension zero the only center is the entire space; a valid separator
must either accept it or return the explicit emptiness row. This establishes
soundness and completeness for every positive fuel, including on an empty graph. -/
theorem run_zero_spec {α : Type} (sep : α × Point → Option RawVec)
    (k : ℕ) (hk : 0<k) (p : α) (Kset : Vec 0 → Prop)
    (hsep : SeparatorValid sep 0 p Kset) :
    (∀ pt, run sep 0 k p = some pt → Kset (interpretPoint 0 pt)) ∧
      ((∃ x, Kset x) → ∃ pt, run sep 0 k p = some pt) := by
  let s := rawInitial 0
  have hw : 0 < s.1.1 := by decide
  have hl : s.1.2.length = 0 := by simp [s,rawInitial]
  have hv := hsep s.1 hw hl
  cases ht : sep (p,s.1) with
  | none =>
    rw [ht] at hv
    have hs : loop sep 0 1 p = (some true,s) := by
      rw [loop_succ_eq,loop_zero_eq]
      change advance sep (0,p) (none,s) = (some true,s)
      simp [advance,ht]
    have he := loop_fixed_from_one sep 0 p (by rw [hs]; rfl) k hk
    have hr : run sep 0 k p = some s.1 := by simp [run,he,hs]
    constructor
    · intro pt hpt
      have hh := Option.some.inj (hr.symm.trans hpt)
      simpa only [hh] using hv
    · intro _
      exact ⟨s.1,hr⟩
  | some h =>
    rw [ht] at hv
    change (if FrankTardos.rawNorm h = 0 then ∀ x, ¬ Kset x else _) at hv
    have hz : FrankTardos.rawNorm h = 0 := by
      by_contra hn
      rw [ite_eq_right hn] at hv
      exact hv.1 (vec_zero_unique _)
    rw [ite_eq_left hz] at hv
    have hs : loop sep 0 1 p = (some false,s) := by
      rw [loop_succ_eq,loop_zero_eq]
      change advance sep (0,p) (none,s) = (some false,s)
      simp [advance,ht,hz]
    have he := loop_fixed_from_one sep 0 p (by rw [hs]; rfl) k hk
    have hr : run sep 0 k p = none := by simp [run,he,hs]
    constructor
    · intro pt hpt
      rw [hr] at hpt
      contradiction
    · rintro ⟨x,hx⟩
      exact (hv x hx).elim

theorem run_zero_sound {α : Type} (sep : α × Point → Option RawVec)
    (k : ℕ) (hk : 0<k) (p : α) (Kset : Vec 0 → Prop)
    (hsep : SeparatorValid sep 0 p Kset) {pt : Point}
    (hs : run sep 0 k p = some pt) : Kset (interpretPoint 0 pt) :=
  (run_zero_spec sep k hk p Kset hsep).1 pt hs

theorem run_zero_complete {α : Type} (sep : α × Point → Option RawVec)
    (k : ℕ) (hk : 0<k) (p : α) (Kset : Vec 0 → Prop)
    (hsep : SeparatorValid sep 0 p Kset) (hx : ∃ x, Kset x) :
    ∃ pt, run sep 0 k p = some pt :=
  (run_zero_spec sep k hk p Kset hsep).2 hx

/-- The accepted zero-dimensional point has the original positive denominator. -/
theorem run_zero_point_wf {α : Type} (sep : α × Point → Option RawVec)
    (k : ℕ) (hk : 0<k) (p : α) (Kset : Vec 0 → Prop)
    (hsep : SeparatorValid sep 0 p Kset) {pt : Point}
    (hs : run sep 0 k p = some pt) : 0 < pt.1 ∧ pt.2.length = 0 := by
  let s := rawInitial 0
  have hw : 0 < s.1.1 := by decide
  have hl : s.1.2.length = 0 := by simp [s,rawInitial]
  have hv := hsep s.1 hw hl
  cases ht : sep (p,s.1) with
  | none =>
    have h1 : loop sep 0 1 p = (some true,s) := by
      rw [loop_succ_eq, loop_zero_eq]
      change advance sep (0,p) (none,s) = (some true,s)
      simp [advance,ht]
    have he := loop_fixed_from_one sep 0 p (by rw [h1]; rfl) k hk
    have hr : run sep 0 k p = some s.1 := by simp [run,he,h1]
    have hpt := Option.some.inj (hr.symm.trans hs)
    simpa only [hpt] using And.intro hw hl
  | some h =>
    rw [ht] at hv
    change (if FrankTardos.rawNorm h = 0 then ∀ x, ¬ Kset x else _) at hv
    have hz : FrankTardos.rawNorm h = 0 := by
      by_contra hn
      rw [ite_eq_right hn] at hv
      exact hv.1 (vec_zero_unique _)
    rw [ite_eq_left hz] at hv
    exact (hv _ (run_zero_sound sep k hk p Kset hsep hs)).elim

end PCTSP.RuntimeRationalFeasV12
