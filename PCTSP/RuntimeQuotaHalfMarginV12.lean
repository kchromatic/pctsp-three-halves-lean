module

public import PCTSP.RuntimeQuotaThresholdNativeV12
public import PCTSP.RuntimeQuotaCompleteV11

@[expose] public section

/-! Exact capped-quota optimizer: one native threshold search followed by
the existing quota-aware polynomial-time rounding machine. The only
external subroutine here is the explicit capped compact join contract. -/
namespace PCTSP.RuntimeQuotaThresholdV12
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
open RuntimeIntegerThreshold (upperInt upperInt_time)
open RuntimeDiscountedOptimize (costScale costScale_pos quotaEnergy_on_grid)
open RuntimeQuotaDirection (CapInput capInputEnc)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

def high (a : QParams) := upperInt a.1
theorem high_time : ComputableInPolyTime high qParamsEnc encNat :=
  upperInt_time.comp (fst _ _)

def test (a : QParams) (i : ℕ) : Bool :=
  if i = 0 then true else !(solve (a,i-1)).1

def index (a : QParams) : ℕ :=
  ((RuntimeRay.bisectStep (test a))^[(high a).size] (0,high a)).1

def find (a : QParams) : Bool × List ℚ :=
  solve (a,index a)

theorem find_time : ComputableInPolyTime find qParamsEnc RuntimeHalfMarginV12.feasEnc := by
  let i := snd qParamsEnc encNat
  have ht : ComputableInPolyTime (fun z : QParams × ℕ => test z.1 z.2)
      (encProd qParamsEnc encNat) encBool :=
    (i.decide_eq' (const 0)).ite_decide (const true)
      (bool_not.comp (solve_time.comp ((fst qParamsEnc encNat).prod (binary_sub' i (const 1)))).fst')
  have hi : ComputableInPolyTime index qParamsEnc encNat :=
    RuntimeRay.bisect_time ht (binary_size.comp high_time) high_time
  exact solve_time.comp (id'.prod hi)

theorem index_spec (a : QParams) (k : ℕ)
    (hk : k < high a) (hf : ∀ j, (solve (a,j)).1 = true ↔ k ≤ j) :
    index a = k := by
  have htest (i : ℕ) : test a i = true ↔ i ≤ k := by
    unfold test
    split
    · simp_all
    · simp only [Bool.not_eq_true',← Bool.not_eq_true,hf]
      omega
  have h0 := (htest 0).mpr (Nat.zero_le _)
  have hhf : test a (high a) = false := by
    rw [← Bool.not_eq_true,htest]
    omega
  have hb : high a ≤ 0+2^(high a).size := by
    simpa using (Nat.lt_size_self (high a)).le
  have hs := ActiveJoin.bisect_spec (test a) (high a).size 0 (high a)
    h0 hhf (by omega) hb
  dsimp only at hs
  rw [← RuntimeRay.bisectStep_spec] at hs
  change 0 ≤ index a ∧ index a < high a ∧
    test a (index a) = true ∧ test a (index a+1) = false ∧ _ at hs
  have h1 := (htest _).mp hs.2.2.1
  have h2 : ¬ index a+1 ≤ k := by
    simpa only [← htest,Bool.not_eq_true] using hs.2.2.2.1
  omega


def optimize (capSolve : CapInput → Mask) (a : QParams) : Bool × Mask :=
  let ans := find a
  let b := RuntimeDiscountedOptimize.withForest a.1
  if ans.1 then (RuntimeQuotaDirection.roundState capSolve (((b.1,a.2),b.2),ans.2)).2
    else (false,[])

theorem optimize_time {capSolve : CapInput → Mask} (htcap : ComputableInPolyTime capSolve capInputEnc maskEnc) :
    ComputableInPolyTime (optimize capSolve) qParamsEnc RuntimeLPFree.joinEnc := by
  let a := id' (encIn := qParamsEnc)
  let b := RuntimeDiscountedOptimize.withForest_time.comp a.fst'
  exact find_time.fst'.ite
    ((RuntimeQuotaDirection.roundState_time htcap).snd'.comp
      (((b.fst'.prod a.snd').prod b.snd').prod find_time.snd'))
    (const (false,[]))
section Semantics
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (k : E ≃ Fin M)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
variable (Q : Finset V → ℕ)
local notation "a" => RuntimeDirection.pack g v k T D U l w
local notation "params" => (a,U.map (fun C => (Q C:ℚ)))

theorem find_spec
    (htEven : Even T.card)
    (lam : ∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U.toFinset, Disjoint T C)
    (hfree : Contraction.FreeInterior g U.toFinset l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (hreg : U.Nodup) (hne : ∃ z, EJ.Feas g T z)
    (mono : ∀ A ∈ U.toFinset, ∀ C ∈ U.toFinset, C ⊆ A → Q A ≤ Q C)
    (hp : ∀ C ∈ U.toFinset, 0 < Q C) (hev : ∀ C ∈ U.toFinset, Even (Q C)) :
    ∃ z : E → ℚ, ∃ j : ℕ, find params = (true,values k z) ∧
      EJ.Feas g T z ∧ (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => Q C) z ≤ (j:ℚ)+1/2 ∧
      ∀ p, EJ.Feas g T p → (j:ℚ) ≤ (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => Q C) p := by
  obtain ⟨hb,hd,hz⟩ := solve_correct g v k T D U l w Q htEven lam ht hfree hl hw mono hp hev hreg
  obtain ⟨J,hJ,hall⟩ := RuntimeQuotaSeparator.integral_minimum g T U.toFinset l w Q lam ht hfree hl hw mono hp hev hne
  obtain ⟨j,hj⟩ := quotaEnergy_on_grid g v k T D U l w Q J hl hw
  have hpos : (0:ℚ) < costScale a := by exact_mod_cast costScale_pos a
  have hhigh := hb J hJ
  rw [hj] at hhigh
  have hh : j < high params := by
    change j < upperInt a
    exact_mod_cast hhigh
  have htest (i : ℕ) : (solve (params,i)).1 = true ↔ j ≤ i := by
    rw [hd]
    constructor
    · rintro ⟨H,hH,hcost⟩
      have ha := Interpolation.admissible_ind hH
      have hh := (mul_le_mul_of_nonneg_left (hall (ind H) ⟨fun e => (ha.1 e).1,ha.2⟩) hpos.le).trans hcost
      rw [hj] at hh
      exact_mod_cast hh
    · intro hi
      refine ⟨J,hJ,?_⟩
      rw [hj]
      exact_mod_cast hi
  have hidx := index_spec params j hh htest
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
    (hcost : Quota.energy g l U.toFinset w (fun C => Q C) (ind J) ≤ Quota.energy g l U.toFinset w (fun C => Q C) z)
    (hnear : (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => Q C) z ≤ (j:ℚ)+1/2)
    (hlo : ∀ p, EJ.Feas g T p → (j:ℚ) ≤
      (costScale a : ℚ) * Quota.energy g l U.toFinset w (fun C => Q C) p) :
    ∀ p, EJ.Feas g T p → Quota.energy g l U.toFinset w (fun C => Q C) (ind J) ≤ Quota.energy g l U.toFinset w (fun C => Q C) p := by
  have hpos : (0:ℚ) < costScale a := by exact_mod_cast costScale_pos a
  obtain ⟨j',hj'⟩ := quotaEnergy_on_grid g v k T D U l w Q J hl hw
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


end Semantics
theorem optimize_spec {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (T : Finset V) (D₀ : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (q : Finset V → ℕ)
    (htEven : Even T.card)
    (lam : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hfree : Contraction.FreeInterior g regions.toFinset l)
    (ht : ∀ C ∈ regions.toFinset, Disjoint T C)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ regions.toFinset, 0 ≤ w C)
    (hreg : regions.Nodup) (hne : ∃ z, EJ.Feas g T z)
    (mono : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, C ⊆ A → q A ≤ q C)
    (hp : ∀ C ∈ regions.toFinset, 0 < q C) (hev : ∀ C ∈ regions.toFinset, Even (q C))
    {capSolve : CapInput → Mask} (hc : RuntimeQuotaDirection.CapCorrect g v k capSolve) :
    ∃ J, optimize capSolve (RuntimeDirection.pack g v k T D₀ regions l w,regions.map (fun C => (q C : ℚ))) =
        (true,mask k J) ∧ Join g T J ∧ Minimal g T J ∧
      ∀ z, EJ.Feas g T z →
        Quota.energy g l regions.toFinset w (fun C => q C) (ind J) ≤
          Quota.energy g l regions.toFinset w (fun C => q C) z := by
  let vs := (Finset.univ : Finset V).toList
  let es := (Finset.univ : Finset E).toList
  obtain ⟨D,hD,hacyc,hl0,hfree'⟩ :=
    RuntimeZeroForest.build_spec g v k regions l vs es (by intro a; simp [vs]) (by intro e; simp [es]) lam hfree
  obtain ⟨z,j,ha,hz,hnear,hlo⟩ := find_spec g v k T D₀ regions l w q htEven lam ht hfree hl hw hreg hne mono hp hev
  obtain ⟨steps,J,hout,_,hj,hm,hcost,_⟩ :=
    RuntimeQuotaDirection.roundState_spec g v k T D regions l w q z htEven lam hacyc hfree' ht hl0
      hl hw vs es (by intro a; simp [vs]) (by intro e; simp [es]) hreg hz mono hp hev capSolve hc
  refine ⟨J,?_,hj,hm,?_⟩
  · have hb : RuntimeDiscountedOptimize.withForest (RuntimeDirection.pack g v k T D₀ regions l w) =
        RuntimeDirection.pack g v k T D regions l w := by
      unfold RuntimeDiscountedOptimize.withForest
      change ((mask v T,(RuntimeZeroForest.build (RuntimeZeroForest.pack g v k regions l),(values k l,regions.map w))),
        (netPack g v k,regions.map (mask v))) = _
      rw [hD]
      rfl
    unfold optimize
    rw [ha,hb]
    change (RuntimeQuotaDirection.roundState capSolve
      (RuntimeQuotaDirection.pack g v k T D regions l w q, values k z)).2 = _
    rw [hout]
  · exact rounding_exact g v k T D₀ regions l w q J z j hl hw hcost hnear hlo

#print axioms find_time
#print axioms index_spec
#print axioms find_spec
#print axioms optimize_time
#print axioms optimize_spec
end PCTSP.RuntimeQuotaThresholdV12
