module

public import PCTSP.RuntimeOraclePolyhedronV11
public import PCTSP.RuntimeRayV8

@[expose] public section

/-! Native polynomial reduction of exact lattice-valued optimization to
threshold feasibility. Only the threshold decision/witness procedure is
external; the exact optimal search itself is a concrete binary TM search.
This is particularly useful when the mathematical integrality theorem
establishes a fixed objective-cost lattice independently of the LP rows. -/
namespace PCTSP.RuntimeOracleLP
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDiscountedSeparator (Primal primalEnc LinearRow linearRowEnc accepts)

/-- A feasibility oracle at a supplied threshold, returning an actual
feasible point if successful. Unlike optimization, no minimum is assumed
or returned. -/
def ThresholdCorrect (feas : ℚ → Bool × Primal) (c : Primal) (F : Primal → Prop) : Prop :=
  (∀ b, (feas b).1 = true ↔ ∃ q, F q ∧ objective c q ≤ b) ∧
  (∀ b, (feas b).1 = true → F (feas b).2 ∧ objective c (feas b).2 ≤ b)

/-- Generic threshold feasibility premise, without an optimization conclusion. -/
def ExactSeparationFeasibility : Prop :=
  ∀ {A : Type} (ea : A ↪ List Bool)
    (dims : A → ℕ × ℕ) (weights : A → Primal) (radius : A → ℚ)
    (sep : A × (Primal × ℚ) → Option LinearRow) (C d : ℕ),
    ComputableInPolyTime dims ea dimEnc →
    ComputableInPolyTime weights ea primalEnc →
    ComputableInPolyTime radius ea encRat →
    ComputableInPolyTime sep (encProd ea (encProd primalEnc encRat)) (encSilentOption linearRowEnc) →
    ∃ feas : A × ℚ → Bool × Primal,
      ComputableInPolyTime feas (encProd ea encRat) (encProd encBool primalEnc) ∧
      ∀ a F, GoodOracle ea a sep (dims a) (weights a) (radius a) F C d →
        ThresholdCorrect (fun b => feas (a,b)) (weights a) F

variable {A : Type} (scale high : A → ℕ) (feas : A × ℚ → Bool × Primal)

def latticeThreshold (a : A) (i : ℕ) : ℚ := ((i : ℚ)-1)/(scale a : ℚ)
def latticeTest (a : A) (i : ℕ) : Bool := !(feas (a,latticeThreshold scale a i)).1

def latticeIndex (a : A) : ℕ :=
  ((RuntimeRay.bisectStep (latticeTest scale feas a))^[(high a).size] (0,high a)).1

def latticeOptimize (a : A) : Bool × Primal :=
  feas (a,(latticeIndex scale high feas a : ℚ)/(scale a : ℚ))

variable {ea : A ↪ List Bool}

theorem latticeThreshold_time (hs : ComputableInPolyTime scale ea encNat) :
    ComputableInPolyTime (fun z : A×ℕ => latticeThreshold scale z.1 z.2)
      (encProd ea encNat) encRat :=
  rat_div' (rat_sub' (rat_natCast.comp (snd ea encNat)) (const 1))
    (rat_natCast.comp (hs.comp (fst ea encNat)))

theorem latticeOptimize_time (hs : ComputableInPolyTime scale ea encNat)
    (hh : ComputableInPolyTime high ea encNat)
    (hf : ComputableInPolyTime feas (encProd ea encRat) (encProd encBool primalEnc)) :
    ComputableInPolyTime (latticeOptimize scale high feas) ea (encProd encBool primalEnc) := by
  have ht := bool_not.comp (hf.comp ((fst ea encNat).prod (latticeThreshold_time scale hs))).fst'
  have hi : ComputableInPolyTime (latticeIndex scale high feas) ea encNat :=
    RuntimeRay.bisect_time ht (binary_size.comp hh) hh
  exact hf.comp (id'.prod (rat_div' (rat_natCast.comp hi) (rat_natCast.comp hs)))

/-- If the minimum value is k/scale, with k smaller than the supplied
binary upper bound, the search returns a true exact optimizer. Notice
that individual feasible objective values need not lie on this lattice. -/
theorem latticeOptimize_spec (a : A) (c : Primal) (F : Primal → Prop)
    (hscale : 0 < scale a) {k : ℕ} (hh : k < high a)
    (hf : ThresholdCorrect (fun b => feas (a,b)) c F)
    (hmin : ∃ q, F q ∧ objective c q = (k:ℚ)/(scale a:ℚ) ∧
      ∀ x, F x → objective c q ≤ objective c x) :
    ∃ q, latticeOptimize scale high feas a = (true,q) ∧ F q ∧
      ∀ x, F x → objective c q ≤ objective c x := by
  obtain ⟨q,hq,hval,hopt⟩ := hmin
  have hs : (0:ℚ) < scale a := by exact_mod_cast hscale
  have htest (i : ℕ) : latticeTest scale feas a i = true ↔ i ≤ k := by
    have hb : (feas (a,latticeThreshold scale a i)).1 = true ↔ k+1 ≤ i := by
      rw [hf.1]
      constructor
      · rintro ⟨x,hx,hxv⟩
        have h := (hopt x hx).trans hxv
        rw [hval,latticeThreshold] at h
        have he := (div_le_div_iff_of_pos_right hs).mp h
        have hc : (k : ℚ)+1 ≤ i := by linarith
        exact_mod_cast hc
      · intro hi
        refine ⟨q,hq,?_⟩
        rw [hval,latticeThreshold,div_le_div_iff_of_pos_right hs]
        have hc : (k : ℚ)+1 ≤ i := by exact_mod_cast hi
        linarith
    simp only [latticeTest,Bool.not_eq_true',← Bool.not_eq_true,hb]
    omega
  have h0 := (htest 0).mpr (Nat.zero_le _)
  have hhf : latticeTest scale feas a (high a) = false := by
    rw [← Bool.not_eq_true,htest]
    omega
  have hb : high a ≤ 0+2^(high a).size := by
    simpa using (Nat.lt_size_self (high a)).le
  have hsearch := ActiveJoin.bisect_spec (latticeTest scale feas a) (high a).size 0 (high a)
    h0 hhf (by omega) hb
  dsimp only at hsearch
  rw [← RuntimeRay.bisectStep_spec] at hsearch
  change 0 ≤ latticeIndex scale high feas a ∧ latticeIndex scale high feas a < high a ∧
    latticeTest scale feas a (latticeIndex scale high feas a) = true ∧
    latticeTest scale feas a (latticeIndex scale high feas a+1) = false ∧ _ at hsearch
  have hk1 := (htest _).mp hsearch.2.2.1
  have hk2 : ¬ latticeIndex scale high feas a+1 ≤ k := by
    simpa only [← htest,Bool.not_eq_true] using hsearch.2.2.2.1
  have hi : latticeIndex scale high feas a = k := by omega
  have hz : (feas (a,(k:ℚ)/(scale a:ℚ))).1 = true :=
    (hf.1 _).mpr ⟨q,hq,hval.le⟩
  have hres := hf.2 _ hz
  refine ⟨(feas (a,(k:ℚ)/(scale a:ℚ))).2,?_,hres.1,?_⟩
  · simp [latticeOptimize,hi,← hz]
  · intro x hx
    exact hres.2.trans (hval ▸ hopt x hx)

#print axioms latticeOptimize_time
#print axioms latticeOptimize_spec
end PCTSP.RuntimeOracleLP
