module

public import PCTSP.WeightOrder

@[expose] public section

/-!
The precise bounded integral coefficient calculation in Appendix A.3.
This is the interface needed from Frank–Tardos weight reduction; the
Frank–Tardos algorithm itself (including complexity) is not formalized here.
For set-valued joins every coefficient is bounded; arbitrary repeated
edge multiplicities would violate this property.
-/
namespace PCTSP.WeightReduction
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
    {J H : Finset E} {l l' : E → ℚ} {w w' : Finset V → ℚ}

def edgeCoeff (J : Finset E) (e : E) : ℕ := if e ∈ J then 1 else 0
def regionCoeff (g : Graph V E) (J : Finset E) (C : Finset V) : ℕ :=
  (J ∩ g.cut C).card - 2

def testNorm (U : Finset (Finset V)) (a : E → ℤ) (d : Finset V → ℤ) : ℕ :=
  (∑ e, (a e).natAbs) + ∑ C ∈ U, (d C).natAbs

def dot (l : E → ℚ) (U : Finset (Finset V)) (w : Finset V → ℚ)
    (a : E → ℤ) (d : Finset V → ℤ) : ℚ :=
  (∑ e, l e * (a e : ℚ)) + ∑ C ∈ U, w C * (d C : ℚ)

def threshold (E : Type) [Fintype E] (U : Finset (Finset V)) : ℕ :=
  (Fintype.card E + U.card)*(Fintype.card E+1)+1

/-- Sign preservation on every test vector of sufficiently small l1 norm.
The output weights are represented as rationals, to accommodate coerced integers. -/
def Preserves (U : Finset (Finset V)) (l l' : E → ℚ) (w w' : Finset V → ℚ) : Prop :=
  ∀ (a : E → ℤ) (d : Finset V → ℤ), testNorm U a d < threshold E U →
    (dot l U w a d ≤ 0 ↔ dot l' U w' a d ≤ 0) ∧
    (0 ≤ dot l U w a d ↔ 0 ≤ dot l' U w' a d)

omit [Fintype E] [DecidableEq V] in
lemma ec_bound (J : Finset E) (e : E) : edgeCoeff J e ≤ 1 := by unfold edgeCoeff; split <;> simp

lemma rc_bound (g : Graph V E) (J : Finset E) (C : Finset V) :
    regionCoeff g J C ≤ Fintype.card E :=
  (Nat.sub_le _ _).trans (card_le_univ _)

lemma score_dot (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (J : Finset E) :
    score g l U w J = dot l U w
      (fun e => (edgeCoeff J e : ℤ)) (fun C => (regionCoeff g J C : ℤ)) := by
  unfold score dot
  congr 1
  · apply sum_congr rfl
    intro e _
    simp [ind,edgeCoeff]
  · apply sum_congr rfl
    intro C _
    rw [mass_ind]
    unfold regionCoeff
    push_cast
    by_cases h : 2 ≤ (J ∩ g.cut C).card
    · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
      norm_num
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      have h' : ((J ∩ g.cut C).card : ℚ) ≤ 2 := by
        exact_mod_cast (show (J ∩ g.cut C).card ≤ 2 by omega)
      rw [max_eq_right (sub_nonpos.mpr h')]
      norm_num

private lemma natAbs_diff_bound {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    ((a : ℤ) - b).natAbs ≤ n := by omega

lemma difference_norm (g : Graph V E) (U : Finset (Finset V)) (J H : Finset E) :
    testNorm U (fun e => (edgeCoeff J e : ℤ) - edgeCoeff H e)
      (fun C => (regionCoeff g J C : ℤ) - regionCoeff g H C) < threshold E U := by
  unfold testNorm threshold
  have he : (∑ e, ((edgeCoeff J e : ℤ) - edgeCoeff H e).natAbs)
      ≤ Fintype.card E * (Fintype.card E+1) := by
    calc
      _ ≤ ∑ _e : E, (Fintype.card E+1) := sum_le_sum fun e _ =>
        natAbs_diff_bound ((ec_bound J e).trans (by omega))
          ((ec_bound H e).trans (by omega))
      _ = _ := by simp
  have hd : (∑ C ∈ U, ((regionCoeff g J C : ℤ) - regionCoeff g H C).natAbs)
      ≤ U.card * (Fintype.card E+1) := by
    calc
      _ ≤ ∑ _C ∈ U, (Fintype.card E+1) := sum_le_sum fun C _ =>
        natAbs_diff_bound ((rc_bound g J C).trans (Nat.le_succ _))
          ((rc_bound g H C).trans (Nat.le_succ _))
      _ = _ := by simp
  rw [Nat.add_mul]
  exact Nat.lt_succ_of_le (Nat.add_le_add he hd)

lemma score_diff (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (J H : Finset E) :
    score g l U w J - score g l U w H =
      dot l U w (fun e => (edgeCoeff J e : ℤ) - edgeCoeff H e)
        (fun C => (regionCoeff g J C : ℤ) - regionCoeff g H C) := by
  rw [score_dot,score_dot]
  simp only [dot,Int.cast_sub,mul_sub,sum_sub_distrib]
  ring

/-- Weight reduction preserves the ordering of *all* edge sets, in
particular the join forests compared in the strong polynomiality argument. -/
theorem compares (h : Preserves U l l' w w') (J H : Finset E) :
    score g l U w J ≤ score g l U w H ↔ score g l' U w' J ≤ score g l' U w' H := by
  have hh := (h _ _ (difference_norm g U J H)).1
  rw [← score_diff,← score_diff] at hh
  exact sub_nonpos.symm.trans (hh.trans sub_nonpos)

theorem best_iff (h : Preserves U l l' w w') :
    Best g T l U w J ↔ Best g T l' U w' J := by
  constructor
  · intro hb
    exact ⟨hb.1,fun H hH => (compares h J H).mp (hb.2 H hH)⟩
  · intro hb
    exact ⟨hb.1,fun H hH => (compares h J H).mpr (hb.2 H hH)⟩

omit [DecidableEq V] [DecidableEq E] in
/-- The manuscript's exact l1 threshold includes the integer box used by
the existing weight-order interface, covering all unit vectors as well. -/
theorem to_weightOrder (h : Preserves U l l' w w') :
    Recovery.WeightOrder U l w l' w' := by
  intro a d ha hd
  have he : (∑ e, (a e).natAbs) ≤ Fintype.card E * (Fintype.card E+1) := by
    calc
      _ ≤ ∑ _e : E, (Fintype.card E+1) := sum_le_sum fun e _ => by
        have hh := abs_le.mp (ha e)
        omega
      _ = _ := by simp
  have hr : (∑ C ∈ U, (d C).natAbs) ≤ U.card * (Fintype.card E+1) := by
    calc
      _ ≤ ∑ _C ∈ U, (Fintype.card E+1) := sum_le_sum fun C hc => by
        have hh := abs_le.mp (hd C hc)
        omega
      _ = _ := by simp
  have hn : testNorm U a d < threshold E U := by
    unfold testNorm threshold
    rw [Nat.add_mul]
    exact Nat.lt_succ_of_le (Nat.add_le_add he hr)
  have hs := h a d hn
  refine ⟨hs.2,?_⟩
  change dot l U w a d = 0 ↔ dot l' U w' a d = 0
  exact ⟨fun hz => le_antisymm (hs.1.mp hz.le) (hs.2.mp hz.ge),
    fun hz => le_antisymm (hs.1.mpr hz.le) (hs.2.mpr hz.ge)⟩

theorem signs (h : Preserves U l l' w w') :
    (∀ e, Recovery.SameSign (l e) (l' e)) ∧
    ∀ C ∈ U, Recovery.SameSign (w C) (w' C) := by
  have hw := to_weightOrder h
  exact ⟨fun e => hw.edge e,fun C hc => hw.region C hc⟩

theorem free_inside (h : Preserves U l l' w w')
    (hf : Contraction.FreeInterior g U l) : Contraction.FreeInterior g U l' := by
  intro C hc S hs hn
  obtain ⟨e,he,ha,hb,h0⟩ := hf C hc S hs hn
  exact ⟨e,he,ha,hb,((signs h).1 e).2.mp h0⟩

end PCTSP.WeightReduction
