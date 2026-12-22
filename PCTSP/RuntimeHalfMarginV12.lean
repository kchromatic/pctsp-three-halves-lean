module

public import PCTSP.RuntimeOracleEpigraphV11
public import PCTSP.RuntimeStrongNativeV11

@[expose] public section

namespace PCTSP.RuntimeHalfMarginV12
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
open RuntimeDiscountedOptimize (costScale costScale_pos score_on_grid)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

abbrev Params := RuntimeDirection.Params
abbrev paramsEnc := RuntimeDirection.paramsEnc
abbrev Feas := Params × ℕ → Bool × List ℚ
abbrev feasEnc := encProd encBool ratListEnc

def test (f : Feas) (a : Params) (i : ℕ) : Bool :=
  if i = 0 then true else !(f (a,i-1)).1

def index (high : Params → ℕ) (f : Feas) (a : Params) : ℕ :=
  ((RuntimeRay.bisectStep (test f a))^[(high a).size] (0,high a)).1

def find (high : Params → ℕ) (f : Feas) (a : Params) : Bool × List ℚ :=
  f (a,index high f a)

theorem find_time {high : Params → ℕ} {f : Feas}
    (hh : ComputableInPolyTime high paramsEnc encNat)
    (hf : ComputableInPolyTime f (encProd paramsEnc encNat) feasEnc) :
    ComputableInPolyTime (find high f) paramsEnc feasEnc := by
  let i := snd paramsEnc encNat
  have ht : ComputableInPolyTime (fun z : Params × ℕ => test f z.1 z.2)
      (encProd paramsEnc encNat) encBool :=
    (i.decide_eq' (const 0)).ite_decide (const true)
      (bool_not.comp (hf.comp ((fst paramsEnc encNat).prod (binary_sub' i (const 1)))).fst')
  have hi : ComputableInPolyTime (index high f) paramsEnc encNat :=
    RuntimeRay.bisect_time ht (binary_size.comp hh) hh
  exact hf.comp (id'.prod hi)

theorem index_spec (high : Params → ℕ) (f : Feas) (a : Params) (k : ℕ)
    (hk : k < high a) (hf : ∀ j, (f (a,j)).1 = true ↔ k ≤ j) :
    index high f a = k := by
  have htest (i : ℕ) : test f a i = true ↔ i ≤ k := by
    unfold test
    split
    · simp_all
    · simp only [Bool.not_eq_true',← Bool.not_eq_true,hf]
      omega
  have h0 := (htest 0).mpr (Nat.zero_le _)
  have hhf : test f a (high a) = false := by
    rw [← Bool.not_eq_true,htest]
    omega
  have hb : high a ≤ 0+2^(high a).size := by
    simpa using (Nat.lt_size_self (high a)).le
  have hs := ActiveJoin.bisect_spec (test f a) (high a).size 0 (high a)
    h0 hhf (by omega) hb
  dsimp only at hs
  rw [← RuntimeRay.bisectStep_spec] at hs
  change 0 ≤ index high f a ∧ index high f a < high a ∧
    test f a (index high f a) = true ∧ test f a (index high f a+1) = false ∧ _ at hs
  have h1 := (htest _).mp hs.2.2.1
  have h2 : ¬ index high f a+1 ≤ k := by
    simpa only [← htest,Bool.not_eq_true] using hs.2.2.2.1
  omega

def ThresholdCorrect (high : Params → ℕ) (f : Feas) : Prop :=
  ∀ {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
      {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (k : E ≃ Fin M)
      (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ),
    Even T.card →
    (∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C) →
    (∀ C ∈ U.toFinset, Disjoint T C) → Contraction.FreeInterior g U.toFinset l →
    (∀ e, 0 ≤ l e) → (∀ C ∈ U.toFinset, 0 ≤ w C) → U.Nodup →
    (∃ z, EJ.Feas g T z) →
    let a := RuntimeDirection.pack g v k T D U l w
    (∀ J : Finset E, Join g T J → (costScale a : ℚ) * score g l U.toFinset w J < high a) ∧
    (∀ j, (f (a,j)).1 = true ↔ ∃ J : Finset E, Join g T J ∧
      (costScale a : ℚ) * score g l U.toFinset w J ≤ j) ∧
    (∀ j, (f (a,j)).1 = true → ∃ z : E → ℚ, (f (a,j)).2 = values k z ∧
      EJ.Feas g T z ∧ (costScale a : ℚ) * Interpolation.energy g l U.toFinset w z ≤ (j:ℚ)+1/2)

def optimize (K : RuntimeJoinInput.KBound) (high : Params → ℕ) (f : Feas) :
    RuntimeLPFree.Optimizer :=
  fun p =>
    let ans := find high f p
    if ans.1 then (RuntimeDirection.roundState K (p,ans.2)).2 else (false,[])

theorem optimize_time (K : RuntimeJoinInput.KBound) {high : Params → ℕ} {f : Feas}
    (hh : ComputableInPolyTime high paramsEnc encNat)
    (hf : ComputableInPolyTime f (encProd paramsEnc encNat) feasEnc) :
    ComputableInPolyTime (optimize K high f) paramsEnc RuntimeLPFree.joinEnc := by
  have ht := find_time hh hf
  exact ht.fst'.ite
    ((RuntimeDirection.roundState_time K).snd'.comp (id'.prod ht.snd'))
    (const (false,[]))

section Semantics
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (k : E ≃ Fin M)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "a" => RuntimeDirection.pack g v k T D U l w

theorem find_spec {high : Params → ℕ} {f : Feas} (hc : ThresholdCorrect high f)
    (htEven : Even T.card)
    (lam : ∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U.toFinset, Disjoint T C)
    (hfree : Contraction.FreeInterior g U.toFinset l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (hreg : U.Nodup) (hne : ∃ z, EJ.Feas g T z) :
    ∃ z : E → ℚ, ∃ j : ℕ, find high f a = (true,values k z) ∧
      EJ.Feas g T z ∧ (costScale a : ℚ) * Interpolation.energy g l U.toFinset w z ≤ (j:ℚ)+1/2 ∧
      ∀ p, EJ.Feas g T p → (j:ℚ) ≤ (costScale a : ℚ) * Interpolation.energy g l U.toFinset w p := by
  obtain ⟨hb,hd,hz⟩ := hc g v k T D U l w htEven lam ht hfree hl hw hreg hne
  obtain ⟨z0,hz0⟩ := hne
  obtain ⟨J,hJ,_,hall⟩ := TwinStep.uniform lam ht hfree hl hw hz0
  obtain ⟨j,hj⟩ := score_on_grid g v k T D U l w J hl hw
  have hpos : (0:ℚ) < costScale a := by exact_mod_cast costScale_pos a
  have hhigh := hb J hJ.1
  rw [hj] at hhigh
  have hh : j < high a := by exact_mod_cast hhigh
  have htest (i : ℕ) : (f (a,i)).1 = true ↔ j ≤ i := by
    rw [hd]
    constructor
    · rintro ⟨H,hH,hcost⟩
      have hh := (mul_le_mul_of_nonneg_left (hJ.2 H hH) hpos.le).trans hcost
      rw [hj] at hh
      exact_mod_cast hh
    · intro hi
      refine ⟨J,hJ.1,?_⟩
      rw [hj]
      exact_mod_cast hi
  have hidx := index_spec high f a j hh htest
  have hyes := (htest j).mpr le_rfl
  obtain ⟨z,hq,hfeas,hcost⟩ := hz j hyes
  refine ⟨z,j,?_,hfeas,hcost,?_⟩
  · simp only [find,hidx]
    exact Prod.ext hyes hq
  · intro p hp
    rw [← hj]
    exact mul_le_mul_of_nonneg_left (hall p hp) hpos.le

theorem rounding_exact (J : Finset E) (z : E → ℚ) (j : ℕ)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (hcost : score g l U.toFinset w J ≤ Interpolation.energy g l U.toFinset w z)
    (hnear : (costScale a : ℚ) * Interpolation.energy g l U.toFinset w z ≤ (j:ℚ)+1/2)
    (hlo : ∀ p, EJ.Feas g T p → (j:ℚ) ≤
      (costScale a : ℚ) * Interpolation.energy g l U.toFinset w p) :
    ∀ p, EJ.Feas g T p → score g l U.toFinset w J ≤ Interpolation.energy g l U.toFinset w p := by
  have hpos : (0:ℚ) < costScale a := by exact_mod_cast costScale_pos a
  obtain ⟨j',hj'⟩ := score_on_grid g v k T D U l w J hl hw
  have h := (mul_le_mul_of_nonneg_left hcost hpos.le).trans hnear
  rw [hj'] at h
  have hnat : j' ≤ j := by
    by_contra hn
    have hh : (j:ℚ)+1 ≤ j' := by exact_mod_cast (show j+1 ≤ j' by omega)
    linarith
  intro p hp
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  rw [hj']
  exact (by exact_mod_cast hnat : (j':ℚ) ≤ j).trans (hlo p hp)

theorem optimize_general_spec (K : RuntimeJoinInput.KBound) {high : Params → ℕ} {f : Feas}
    (hc : ThresholdCorrect high f)
    (htEven : Even T.card)
    (lam : ∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hacyc : ExecutableRestoreV8.Acyclic g D)
    (hfree : Contraction.FreeInterior g U.toFinset (ExecutableRestoreV8.indicator D))
    (ht : ∀ C ∈ U.toFinset, Disjoint T C)
    (hl0 : ∀ e ∈ D, l e = 0)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (hreg : U.Nodup) (hne : ∃ z, EJ.Feas g T z) :
    ∃ J, optimize K high f a = (true,mask k J) ∧ Join g T J ∧ Minimal g T J ∧
      ∀ z, EJ.Feas g T z → score g l U.toFinset w J ≤ Interpolation.energy g l U.toFinset w z := by
  have hf : Contraction.FreeInterior g U.toFinset l := by
    intro C hC S hS hne
    obtain ⟨e,he,hac,hbc,hzero⟩ := hfree C hC S hS hne
    refine ⟨e,he,hac,hbc,hl0 e ?_⟩
    by_contra hn
    simp [ExecutableRestoreV8.indicator,hn] at hzero
  obtain ⟨z,j,ha,hz,hnear,hlo⟩ := find_spec g v k T D U l w hc htEven lam ht hf hl hw hreg hne
  let vs := (Finset.univ : Finset V).toList
  let es := (Finset.univ : Finset E).toList
  obtain ⟨steps,J,hout,_,hj,hm,hcost,_⟩ :=
    RuntimeDirection.roundState_general_spec g v k T D U l w z htEven lam hacyc hfree ht hl0
      hl hw vs es (by intro vv; simp [vs]) (by intro e; simp [es]) hreg hz K
  exact ⟨J,by simp [optimize,ha,hout],hj,hm,
    rounding_exact g v k T D U l w J z j hl hw hcost hnear hlo⟩

end Semantics

theorem optimize_correct (K : RuntimeJoinInput.KBound) {high : Params → ℕ} {f : Feas}
    (hc : ThresholdCorrect high f) :
    RuntimeLPFree.OptimizerCorrect (optimize K high f) := by
  intro V E _ _ _ _ N M g v k T U l w R ff htEven hfam hq ht hl0 hl hw hreg hne
  have lam : ∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C :=
    fun A hA C hC => ff.laminar A (hfam hA) C (hfam hC)
  obtain ⟨z,j,ha,hz,hnear,hlo⟩ :=
    find_spec g v k T ff.D U l w hc htEven lam ht (ff.free hfam hq hl0) hl hw hreg hne
  let vs := (Finset.univ : Finset V).toList
  let es := (Finset.univ : Finset E).toList
  obtain ⟨steps,J,hout,_,hj,hm,hcost,_⟩ :=
    RuntimeDirection.roundState_spec g v k T U l w ff htEven hfam hq ht hl0 hl hw
      vs es (by intro a; simp [vs]) (by intro e; simp [es]) hreg K z hz
  exact ⟨J,by simp [optimize,ha,hout],hj,hm,
    rounding_exact g v k T ff.D U l w J z j hl hw hcost hnear hlo⟩

def standalone (K : RuntimeJoinInput.KBound) (high : Params → ℕ) (f : Feas) (a : Params) : Bool × Mask :=
  optimize K high f (RuntimeDiscountedOptimize.withForest a)

theorem standalone_time (K : RuntimeJoinInput.KBound) {high : Params → ℕ} {f : Feas}
    (hh : ComputableInPolyTime high paramsEnc encNat)
    (hf : ComputableInPolyTime f (encProd paramsEnc encNat) feasEnc) :
    ComputableInPolyTime (standalone K high f) paramsEnc RuntimeLPFree.joinEnc :=
  (optimize_time K hh hf).comp RuntimeDiscountedOptimize.withForest_time

theorem standalone_spec (K : RuntimeJoinInput.KBound) {high : Params → ℕ} {f : Feas}
    (hc : ThresholdCorrect high f)
    {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (T : Finset V) (D₀ : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (htEven : Even T.card)
    (lam : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hfree : Contraction.FreeInterior g regions.toFinset l)
    (ht : ∀ C ∈ regions.toFinset, Disjoint T C)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ regions.toFinset, 0 ≤ w C)
    (hreg : regions.Nodup) (hne : ∃ z, EJ.Feas g T z) :
    ∃ J, standalone K high f (RuntimeDirection.pack g v k T D₀ regions l w) = (true,mask k J) ∧
      Best g T l regions.toFinset w J ∧ Minimal g T J ∧
      ∀ z, EJ.Feas g T z → Model.score g l regions.toFinset w J ≤
        Interpolation.energy g l regions.toFinset w z := by
  let vs := (Finset.univ : Finset V).toList
  let es := (Finset.univ : Finset E).toList
  obtain ⟨D,hD,hacyc,hl0,hfree'⟩ :=
    RuntimeZeroForest.build_spec g v k regions l vs es (by intro a; simp [vs]) (by intro e; simp [es]) lam hfree
  obtain ⟨J,hraw,hj,hm,hcomp⟩ := optimize_general_spec g v k T D regions l w K hc htEven
    lam hacyc hfree' ht hl0 hl hw hreg hne
  refine ⟨J,?_,⟨hj,?_⟩,hm,hcomp⟩
  · have hf : RuntimeDiscountedOptimize.withForest (RuntimeDirection.pack g v k T D₀ regions l w) =
        RuntimeDirection.pack g v k T D regions l w := by
      unfold RuntimeDiscountedOptimize.withForest
      change ((mask v T,(RuntimeZeroForest.build (RuntimeZeroForest.pack g v k regions l),(values k l,regions.map w))),
        (netPack g v k,regions.map (mask v))) = _
      rw [hD]
      rfl
    rwa [standalone,hf]
  · intro H hh
    have hz := Interpolation.admissible_ind hh
    exact hcomp (ind H) ⟨fun e => (hz.1 e).1,hz.2⟩

theorem standalone_exact (K : RuntimeJoinInput.KBound) {high : Params → ℕ} {f : Feas}
    (hc : ThresholdCorrect high f) : RuntimeStrong.Exact (standalone K high f) := by
  intro V E _ _ _ _ n m g v k T D regions l w ht hr hR hconn hl hw hl0 hf
  obtain ⟨J,hraw,hbest,hm,_⟩ := standalone_spec K hc g v k T D regions l w ht
    (fun A hA C hC => (hR C hC).2.2 A hA) hf (fun C hC => (hR C hC).2.1)
    hl hw hr ⟨fun _ => 1,RuntimeStrong.connected_feasible g T hconn ht⟩
  exact ⟨J,hraw,hbest,hm⟩

#print axioms find_time
#print axioms index_spec
#print axioms optimize_correct
#print axioms standalone_exact
end PCTSP.RuntimeHalfMarginV12
