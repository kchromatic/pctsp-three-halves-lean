module

public import Mathlib.Data.List.GetD
public import PCTSP.IntegerThresholdV12
public import PCTSP.RuntimeDiscountedRowsSpecV10
public import PCTSP.RuntimeJoinInputSpecV8

@[expose] public section

namespace PCTSP.RuntimeIntegerThreshold
open Finset Model RuntimeGraphOps
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

abbrev Input := Params × (ℕ × List ℚ)
abbrev inputEnc := encProd paramsEnc (encProd encNat ratListEnc)
abbrev Row := List ℚ × ℚ
abbrev rowEnc := encProd ratListEnc encRat

def graph (p : Input) : Net := p.1.2.1
def regions (p : Input) : List Mask := p.1.2.2
def lengths (p : Input) : List ℚ := p.1.1.2.2.1
def tolls (p : Input) : List ℚ := p.1.1.2.2.2
def point (p : Input) : List ℚ := p.2.2
def boxKind (p : Input) (i : ℕ) : ℕ :=
  if (point p).getD i 0 < 0 then 1 else if 2 < (point p).getD i 0 then 2 else 0
def boxBad (p : Input) : Option ℕ :=
  (List.range (graph p).2.length).find? fun i => boxKind p i != 0
def boxRow (p : Input) (i : ℕ) : Row :=
  if boxKind p i = 1 then (RuntimeDiscountedSeparator.unitVec (graph p).2.length i (-1),0)
  else (RuntimeDiscountedSeparator.unitVec (graph p).2.length i 1,2)

def oddInput (p : Input) : RuntimeOddCut.Input := ((graph p,p.1.1.1),RuntimeJoinInput.start (point p))
def checkOdd (p : Input) : Option RuntimeOddCut.Row := RuntimeOddCut.separate (oddInput p)
def oddRow (p : Input) (r : RuntimeOddCut.Row) : Row :=
  (RuntimeDiscountedSeparator.maskVec (cutMask (graph p) r.2.2) (-1),-1)

def active (p : Input) (j : ℕ) : Bool :=
  decide (2 < cutMass (graph p) ((regions p).getD j []) (point p))
def activeToll (p : Input) (j : ℕ) : ℚ := if active p j then (tolls p).getD j 0 else 0
def edgeToll (p : Input) (i j : ℕ) : ℚ :=
  if (cutMask (graph p) ((regions p).getD j [])).getD i false then activeToll p j else 0
def coeff (p : Input) (i : ℕ) : ℚ :=
  (lengths p).getD i 0 + ((List.range (regions p).length).map (edgeToll p i)).sum
def coeffs (p : Input) : List ℚ := (List.range (graph p).2.length).map (coeff p)
def offset (p : Input) : ℚ := 2 * ((List.range (regions p).length).map (activeToll p)).sum
def costRow (p : Input) : Row := (coeffs p,threshold p.1 p.2.1 + offset p)
def costBad (p : Input) : Bool := decide ((costRow p).2 < ratDot (costRow p).1 (point p))
def separate (p : Input) : Option Row :=
  if let some i := boxBad p then some (boxRow p i)
  else if let some r := checkOdd p then some (oddRow p r)
  else if costBad p then some (costRow p) else none

section Time
theorem graph_time : ComputableInPolyTime graph inputEnc netEnc := (fst _ _).snd'.fst'
theorem regions_time : ComputableInPolyTime regions inputEnc (encList maskEnc) := (fst _ _).snd'.snd'
theorem lengths_time : ComputableInPolyTime lengths inputEnc ratListEnc := (fst _ _).fst'.snd'.snd'.fst'
theorem tolls_time : ComputableInPolyTime tolls inputEnc ratListEnc := (fst _ _).fst'.snd'.snd'.snd'
theorem point_time : ComputableInPolyTime point inputEnc ratListEnc := (snd _ _).snd'
theorem boxKind_time : ComputableInPolyTime (fun x : Input × ℕ => boxKind x.1 x.2)
    (encProd inputEnc encUnary) encUnary := by
  let z := listGetDWithInput (point_time.comp (fst _ _)) (snd _ _) (0:ℚ)
  exact ((rat_lt' z (const 0)).ite (const (encOut := encUnary) 1) ((rat_lt' (const 2) z).ite (const 2) (const 0))).of_enc_eq (by intro x; simp [boxKind, Function.comp_apply])
theorem boxBad_time : ComputableInPolyTime boxBad inputEnc (encSilentOption encUnary) := by
  have t := range.comp ((length_list edgeEnc).comp graph_time.snd')
  exact findWithInput t (bool_not.comp (boxKind_time.decide_eq' (const 0)))
theorem boxRow_time : ComputableInPolyTime (fun x : Input × ℕ => boxRow x.1 x.2)
    (encProd inputEnc encUnary) rowEnc := by
  let p := fst inputEnc encUnary
  let i := snd inputEnc encUnary
  have m := (length_list edgeEnc).comp (graph_time.comp p).snd'
  have mk := RuntimeDiscountedSeparator.unitVec_time
  exact ((boxKind_time.decide_eq' (const 1)).ite ((mk.comp ((m.prod i).prod (const (-1:ℚ)))).prod (const (encOut := encRat) 0))
    ((mk.comp ((m.prod i).prod (const (1:ℚ)))).prod (const 2))).of_enc_eq (by intro x; simp [boxRow, Function.comp_apply])
theorem oddInput_time : ComputableInPolyTime oddInput inputEnc RuntimeOddCut.inputEnc :=
  (graph_time.prod (fst paramsEnc (encProd encNat ratListEnc)).fst'.fst').prod
    (RuntimeJoinInput.start_time.comp point_time)
theorem checkOdd_time : ComputableInPolyTime checkOdd inputEnc (encSilentOption RuntimeOddCut.rowEnc) :=
  RuntimeOddCut.separate_time.comp oddInput_time
theorem oddRow_time : ComputableInPolyTime (fun x : Input × RuntimeOddCut.Row => oddRow x.1 x.2)
    (encProd inputEnc RuntimeOddCut.rowEnc) rowEnc :=
  (RuntimeDiscountedSeparator.maskVec_time.comp ((cutMask_time.comp
    ((graph_time.comp (fst _ _)).prod (snd _ _).snd'.snd')).prod (const (-1:ℚ)))).prod (const (-1:ℚ))
theorem active_time : ComputableInPolyTime (fun x : Input × ℕ => active x.1 x.2)
    (encProd inputEnc encUnary) encBool := by
  let p := fst inputEnc encUnary
  let i := snd inputEnc encUnary
  have c := cutMass_time.comp (((graph_time.comp p).prod (listGetDWithInput (regions_time.comp p) i [])).prod (point_time.comp p))
  exact rat_lt' (const 2) c
theorem activeToll_time : ComputableInPolyTime (fun x : Input × ℕ => activeToll x.1 x.2)
    (encProd inputEnc encUnary) encRat :=
  active_time.ite (listGetDWithInput (tolls_time.comp (fst _ _)) (snd _ _) (0:ℚ)) (const 0)
theorem edgeToll_time : ComputableInPolyTime (fun x : (Input × ℕ) × ℕ => edgeToll x.1.1 x.1.2 x.2)
    (encProd (encProd inputEnc encUnary) encUnary) encRat := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) encUnary)
  let p := x.fst'.fst'
  have c := cutMask_time.comp ((graph_time.comp p).prod (listGetDWithInput (regions_time.comp p) x.snd' []))
  exact ((listGetDWithInput c x.fst'.snd' false).ite (activeToll_time.comp (p.prod x.snd')) (const (encOut := encRat) 0)).of_enc_eq (by intro y; simp [edgeToll,Function.comp_apply])
theorem coeff_time : ComputableInPolyTime (fun x : Input × ℕ => coeff x.1 x.2)
    (encProd inputEnc encUnary) encRat := by
  let p := fst inputEnc encUnary
  have n := (length_list maskEnc).comp (regions_time.comp p)
  exact rat_add' (listGetDWithInput (lengths_time.comp p) (snd _ _) (0:ℚ))
    (rat_sum.comp (listTabulate n edgeToll_time))
theorem coeffs_time : ComputableInPolyTime coeffs inputEnc ratListEnc :=
  listTabulate ((length_list edgeEnc).comp graph_time.snd') coeff_time
theorem offset_time : ComputableInPolyTime offset inputEnc encRat :=
  rat_mul' (const 2) (rat_sum.comp (listTabulate ((length_list maskEnc).comp regions_time) activeToll_time))
theorem costRow_time : ComputableInPolyTime costRow inputEnc rowEnc := by
  let p := id' (encIn := inputEnc)
  exact coeffs_time.prod (rat_add' (threshold_time.comp (p.fst'.prod p.snd'.fst')) offset_time)
theorem costBad_time : ComputableInPolyTime costBad inputEnc encBool :=
  rat_lt' costRow_time.snd' (ratDot_time.comp (costRow_time.fst'.prod point_time))
theorem separate_time : ComputableInPolyTime separate inputEnc (encSilentOption rowEnc) := by
  let i := optionGetDWithInput boxBad_time (const 0)
  let r := optionGetDWithInput checkOdd_time (const ((false,false),0,[]))
  let mk := optionSome rowEnc
  exact ((optionIsSome boxBad_time).ite (mk.comp (boxRow_time.comp (id'.prod i)))
    ((optionIsSome checkOdd_time).ite (mk.comp (oddRow_time.comp (id'.prod r)))
      (costBad_time.ite (mk.comp costRow_time) (const none)))).of_enc_eq (by
        intro p; cases h : boxBad p <;> cases h' : checkOdd p <;> cases h'' : costBad p <;>
          simp [separate,h,h',h'',Function.comp_apply])

end Time

section Typed
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
variable (j : ℕ) (z : E → ℚ)
local notation "a" => RuntimeDirection.pack g v k T D U l w
local notation "p" => (a,(j,values k z))
local notation "H" => U.toFinset.filter (fun C => 2 < mass z (g.cut C))
open RuntimeDiscountedSeparator (dot_unit dot_mask)

@[simp] theorem graph_pack : graph p = netPack g v k := rfl
@[simp] theorem lengths_pack : lengths p = values k l := rfl
@[simp] theorem regions_pack : regions p = U.map (mask v) := rfl
@[simp] theorem tolls_pack : tolls p = U.map w := rfl
@[simp] theorem point_pack : point p = values k z := rfl

theorem boxKind_pack (e : E) :
    boxKind p (k e).val = (if z e < 0 then 1 else if 2 < z e then 2 else 0) := by
  rw [boxKind,point_pack,values_get]
theorem boxBad_spec :
    (boxBad p = none ∧ ∀ e, 0 ≤ z e ∧ z e ≤ 2) ∨
    (∃ e, boxBad p = some (k e).val ∧ (z e < 0 ∨ 2 < z e)) := by
  cases h : boxBad p with
  | none =>
    left; refine ⟨rfl,fun e => ?_⟩
    have hh := List.find?_eq_none.mp h (k e).val (by simp [graph_pack])
    rw [boxKind_pack g v k T D U l w j z] at hh
    by_cases h₁ : z e < 0
    · simp [h₁] at hh
    · by_cases h₂ : 2 < z e
      · simp [h₁,h₂] at hh
      · exact ⟨le_of_not_gt h₁,le_of_not_gt h₂⟩
  | some i =>
    have hi : i < m := by simpa [boxBad,graph_pack] using List.mem_of_find?_eq_some h
    let e := k.symm ⟨i,hi⟩
    have he : (k e).val = i := by simp [e]
    have hb := List.find?_some h
    rw [← he,boxKind_pack g v k T D U l w j z] at hb
    right; refine ⟨e,by simp [he],?_⟩
    by_cases h₁ : z e < 0
    · exact Or.inl h₁
    · by_cases h₂ : 2 < z e
      · exact Or.inr h₂
      · simp [h₁,h₂] at hb

/-- If a clipped odd cut is deficient, it contains no clipped coordinate. -/
theorem deficient_clip (hz : ∀ e, 0 ≤ z e) (S : Finset V)
    (hbad : mass (TwinStep.clip z) (g.cut S) < 1) : mass z (g.cut S) < 1 := by
  have hh (e : E) (he : e ∈ g.cut S) : z e ≤ 1 := by
    by_contra! h
    have hsingle := single_le_sum (f := TwinStep.clip z)
      (fun i _ => le_min (hz i) zero_le_one) he
    rw [TwinStep.clip,min_eq_right h.le] at hsingle
    exact (not_le_of_gt hbad) hsingle
  have heq : mass (TwinStep.clip z) (g.cut S) = mass z (g.cut S) :=
    sum_congr rfl fun e he => min_eq_left (hh e he)
  rwa [heq] at hbad

theorem checkOdd_spec (ht : Even T.card) (hz : ∀ e, 0 ≤ z e) :
    (checkOdd p = none ∧ ∀ S, oddCut T S → 1 ≤ mass z (g.cut S)) ∨
    (∃ S, checkOdd p = some ((true,false),0,mask v S) ∧ oddCut T S ∧ mass z (g.cut S) < 1) := by
  have hEq : oddInput p = RuntimeDiscountedSeparator.oddInput
      (RuntimeDiscountedSeparator.pack g v k T D U l w (TwinStep.clip z) (fun _ => 0) 0) := by
    change ((a.2.1,a.1.1),( (WTAP.Frontier.scale (RuntimeJoinInput.clipped (values k z)) : ℤ),
       RuntimeActiveData.clearCosts (RuntimeJoinInput.clipped (values k z)))) = _
    rw [RuntimeJoinInput.clipped_values]
    rfl
  have heq : checkOdd p = RuntimeDiscountedSeparator.checkOdd
      (RuntimeDiscountedSeparator.pack g v k T D U l w (TwinStep.clip z) (fun _ => 0) 0) := by
    unfold checkOdd RuntimeDiscountedSeparator.checkOdd
    rw [hEq]
  rcases RuntimeDiscountedSeparator.checkOdd_spec g v k T D U l w (TwinStep.clip z) (fun _ => 0) 0 ht with h|h|h|h
  · left; refine ⟨heq.trans h.1,fun S hS => (h.2.2 S hS).trans ?_⟩
    exact sum_le_sum fun e _ => min_le_left _ _
  · obtain ⟨e,_,he⟩ := h
    exact False.elim ((not_lt_of_ge (le_min (hz e) zero_le_one)) he)
  · obtain ⟨e,_,he⟩ := h
    exact False.elim ((not_lt_of_ge (min_le_right _ _)) he)
  · obtain ⟨S,hs,ho,hb⟩ := h
    right
    exact ⟨S,heq.trans hs,ho,deficient_clip g z hz S hb⟩

theorem activeToll_pack (i : ℕ) (hi : i < U.length) :
    activeToll p i = if 2 < mass z (g.cut U[i]) then w U[i] else 0 := by
  have hi₀ : i < (U.map (mask v)).length := by simpa using hi
  have hi₁ : i < (U.map w).length := by simpa using hi
  rw [activeToll,active,regions_pack,tolls_pack,graph_pack,point_pack,
    List.getD_eq_getElem _ _ hi₀,List.getD_eq_getElem _ _ hi₁,List.getElem_map,List.getElem_map,cutMass_mask]
  simp
theorem edgeToll_pack (e : E) (i : ℕ) (hi : i < U.length) :
    edgeToll p (k e).val i = if 2 < mass z (g.cut U[i]) ∧ e ∈ g.cut U[i] then w U[i] else 0 := by
  have hi₀ : i < (U.map (mask v)).length := by simpa using hi
  rw [edgeToll,regions_pack,graph_pack,List.getD_eq_getElem _ _ hi₀,List.getElem_map,cutMask_mask,mask_get,
    activeToll_pack g v k T D U l w j z i hi]
  by_cases hh : e ∈ g.cut U[i] <;> simp [hh]

theorem coeff_pack (hU : U.Nodup) (e : E) :
    coeff p (k e).val = Interpolation.tariff g l H w e := by
  unfold coeff
  rw [lengths_pack,values_get,regions_pack,List.length_map]
  have hlist : (List.range U.length).map (edgeToll p (k e).val) =
      U.map (fun C => if 2 < mass z (g.cut C) ∧ e ∈ g.cut C then w C else 0) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.length_map,List.length_range] at hi
      simp only [List.getElem_map,List.getElem_range]
      exact edgeToll_pack g v k T D U l w j z e i hi
  rw [hlist,RuntimeDirection.sum_regions U _ hU]
  unfold Interpolation.tariff Second.load
  congr 1
  rw [sum_filter]
  exact sum_congr rfl fun C _ => by by_cases h : 2 < mass z (g.cut C) <;> simp [h]

theorem coeffs_pack (hU : U.Nodup) :
    coeffs p = values k (Interpolation.tariff g l H w) := by
  unfold coeffs
  rw [graph_pack,netPack_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  rw [k.symm_apply_apply]
  exact coeff_pack g v k T D U l w j z hU e

theorem offset_pack (hU : U.Nodup) : offset p = 2 * ∑ C ∈ H,w C := by
  unfold offset
  rw [regions_pack,List.length_map]
  have hlist : (List.range U.length).map (activeToll p) =
      U.map (fun C => if 2 < mass z (g.cut C) then w C else 0) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.length_map,List.length_range] at hi
      simp only [List.getElem_map,List.getElem_range]
      exact activeToll_pack g v k T D U l w j z i hi
  rw [hlist,RuntimeDirection.sum_regions U _ hU,sum_filter]

/-- Every active affine piece is a global lower bound on energy. At the
query it is exactly equal to energy, even outside the [0,1] box. -/
theorem subgradient_bound (hU : U.Nodup) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (x : E → ℚ) :
    ratDot (coeffs p) (values k x) - offset p ≤ Interpolation.energy g l U.toFinset w x := by
  rw [coeffs_pack g v k T D U l w j z hU,offset_pack g v k T D U l w j z hU,ratDot_values,
    Interpolation.cost_tariff,Interpolation.energy]
  have he : (∑ C ∈ H,w C * mass x (g.cut C)) - 2 * ∑ C ∈ H,w C =
      ∑ C ∈ H,w C * (mass x (g.cut C)-2) := by
    rw [mul_comm (2:ℚ),Finset.sum_mul,← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro C hC
    ring
  have hb : (∑ C ∈ H,w C * (mass x (g.cut C)-2)) ≤
      ∑ C ∈ U.toFinset,w C * max (mass x (g.cut C)-2) 0 := by
    rw [sum_filter]
    apply sum_le_sum
    intro C hC
    split
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw C hC)
    · exact mul_nonneg (hw C hC) (le_max_right _ _)
  linarith

theorem subgradient_exact (hU : U.Nodup) :
    ratDot (coeffs p) (values k z) - offset p = Interpolation.energy g l U.toFinset w z := by
  rw [coeffs_pack g v k T D U l w j z hU,offset_pack g v k T D U l w j z hU,ratDot_values,
    Interpolation.cost_tariff,Interpolation.energy]
  have he : (∑ C ∈ H,w C * mass z (g.cut C)) - 2 * ∑ C ∈ H,w C =
      ∑ C ∈ H,w C * (mass z (g.cut C)-2) := by
    rw [mul_comm (2:ℚ),Finset.sum_mul,← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro C hC
    ring
  have hb : (∑ C ∈ H,w C * (mass z (g.cut C)-2)) =
      ∑ C ∈ U.toFinset,w C * max (mass z (g.cut C)-2) 0 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro C hC
    by_cases h : 2 < mass z (g.cut C)
    · simp [h,max_eq_left (sub_nonneg.mpr h.le)]
    · simp [h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  linarith

/-- Strong separation at any rational query of the promised dimension. -/
theorem separate_spec (hU : U.Nodup) (ht : Even T.card)
    (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) :
    (separate p = none ∧ Feasible g T U.toFinset l w a j z) ∨
    (∃ row, separate p = some row ∧ row.1.length = m ∧
      row.2 < ratDot row.1 (values k z) ∧
      ∀ x, Feasible g T U.toFinset l w a j x → ratDot row.1 (values k x) ≤ row.2) := by
  rcases boxBad_spec g v k T D U l w j z with ⟨hb,hbox⟩|⟨e,hb,hbox⟩
  · rcases checkOdd_spec g v k T D U l w j z ht (fun e => (hbox e).1) with
      ⟨ho,hcut⟩|⟨S,ho,hodd,hbad⟩
    · by_cases hc : costBad p = true
      · right
        refine ⟨costRow p,by simp [separate,hb,ho,hc],?_,?_,?_⟩
        · simp [costRow,coeffs,graph_pack]
        · exact of_decide_eq_true hc
        · intro x hx
          have hb := subgradient_bound g v k T D U l w j z hU hw x
          change ratDot (coeffs p) (values k x) ≤ threshold a j + offset p
          linarith [hx.2.2]
      · left
        refine ⟨by simp [separate,hb,ho,hc],⟨fun e => (hbox e).1,hcut⟩,fun e => (hbox e).2,?_⟩
        have hbad : ratDot (coeffs p) (values k z) ≤ threshold a j + offset p := by
          exact le_of_not_gt (fun h => hc (decide_eq_true h))
        have he := subgradient_exact g v k T D U l w j z hU
        linarith
    · right
      refine ⟨oddRow p ((true,false),0,mask v S),by simp [separate,hb,ho],?_,?_,?_⟩
      · simp [oddRow,RuntimeDiscountedSeparator.maskVec,graph_pack,cutMask_mask]
      · simp [oddRow,graph_pack,cutMask_mask,dot_mask]
        linarith
      · intro x hx
        have hh := hx.1.2 S hodd
        simp [oddRow,graph_pack,cutMask_mask,dot_mask]
        linarith
  · right
    refine ⟨boxRow p (k e).val,by simp [separate,hb],?_,?_,?_⟩
    · by_cases hh : boxKind p (k e).val = 1 <;> simp [boxRow,hh,RuntimeDiscountedSeparator.unitVec,graph_pack]
    · rcases hbox with h|h
      · simp [boxRow,boxKind_pack g v k T D U l w j z e,h,graph_pack,dot_unit]
      · have hh : ¬ z e < 0 := by linarith
        simp [boxRow,boxKind_pack g v k T D U l w j z e,hh,h,graph_pack,dot_unit,h]
    · intro x hx
      rcases hbox with h|h
      · have hh := hx.1.1 e
        simp [boxRow,boxKind_pack g v k T D U l w j z e,h,graph_pack,dot_unit]
        linarith
      · have hh : ¬ z e < 0 := by linarith
        simp [boxRow,boxKind_pack g v k T D U l w j z e,hh,h,graph_pack,dot_unit,hx.2.1 e]

/-- Lift the typed specification to the actual query list. -/
theorem separate_raw_spec (hU : U.Nodup) (ht : Even T.card)
    (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) (q : List ℚ) (hq : q.length = m) :
    (separate (a,(j,q)) = none ∧ RawFeasible g k T U.toFinset l w a j q) ∨
    (∃ row, separate (a,(j,q)) = some row ∧ row.1.length = m ∧
      row.2 < ratDot row.1 q ∧
      ∀ x, RawFeasible g k T U.toFinset l w a j x → ratDot row.1 x ≤ row.2) := by
  obtain ⟨z,rfl⟩ := values_surj k hq
  rcases separate_spec g v k T D U l w j z hU ht hw with ⟨h,hf⟩|⟨r,h,hs,hb,hv⟩
  · exact Or.inl ⟨h,z,rfl,hf⟩
  · right
    refine ⟨r,h,hs,hb,?_⟩
    rintro x ⟨x',rfl,hx⟩
    exact hv x' hx

end Typed

/-- Rational decoding of the fixed-point center representation. -/
abbrev IntPoint := ℕ × List ℤ
abbrev intPointEnc := encProd encNat (encList encIntBin)
abbrev intInputEnc := encProd (encProd paramsEnc encNat) intPointEnc

def decodePoint (c : IntPoint) : List ℚ := c.2.map fun (t : ℤ) => (t : ℚ) / (c.1 : ℚ)
def separateInteger (b : (Params × ℕ) × IntPoint) : Option (List ℤ) :=
  (separate (b.1.1,(b.1.2,decodePoint b.2))).map fun row => RuntimeActiveData.clearCosts row.1

theorem decodePoint_time : ComputableInPolyTime decodePoint intPointEnc ratListEnc := by
  let c := fst intPointEnc encIntBin
  let t := snd intPointEnc encIntBin
  exact mapWithInput (f := fun c (t : ℤ) => (t:ℚ)/(c.1:ℚ)) (snd encNat (encList encIntBin)) (rat_div' (rat_intCast.comp t) (rat_natCast.comp c.fst'))

theorem separateInteger_time : ComputableInPolyTime separateInteger intInputEnc (encOption (encList encIntBin)) := by
  let b := id' (encIn := intInputEnc)
  have f := separate_time.comp (b.fst'.fst'.prod (b.fst'.snd'.prod (decodePoint_time.comp b.snd')))
  let x := optionGetDWithInput f (const ([],0))
  exact ((optionIsSome f).ite ((optionSome (encList encIntBin)).comp (RuntimeActiveData.clearCosts_time.comp x.fst'))
    (const none)).of_enc_eq (by intro b; cases h : separate (b.1.1,(b.1.2,decodePoint b.2)) <;>
      simp [separateInteger,h,Function.comp_apply])


theorem scaled_dot {m : ℕ} (r x : List ℚ) (hr : r.length = m) (hx : x.length = m) :
    ratDot ((RuntimeActiveData.clearCosts r).map (fun (t : ℤ) => (t : ℚ))) x =
      (WTAP.Frontier.scale r : ℚ) * ratDot r x := by
  let k := Equiv.refl (Fin m)
  obtain ⟨a,ha⟩ := values_surj k hr
  obtain ⟨b,hb⟩ := values_surj k hx
  have he : (RuntimeActiveData.clearCosts r).map (fun (t : ℤ) => (t : ℚ)) =
      values k (fun e => (WTAP.Frontier.scale r : ℚ) * a e) := by
    apply List.ext_getElem
    · simp only [RuntimeActiveData.clearCosts,WTAP.Frontier.Active.clear,List.length_map,values_length,hr]
    · intro i hi hj
      have hi' : i < (RuntimeActiveData.clearCosts r).length := by simpa using hi
      have hri : i < r.length := by simpa [RuntimeActiveData.clearCosts,WTAP.Frontier.Active.clear] using hi'
      have hi'' : i < m := by simpa using hj
      simp only [values,RuntimeActiveData.costList,List.getElem_ofFn,List.getElem_map,k,Equiv.refl_symm,Equiv.refl_apply]
      rw [← List.getD_eq_getElem _ _ hi',RuntimeActiveData.clearCosts,WTAP.Frontier.Active.clear_get]
      have h : r.getD i 0 = a ⟨i,hi''⟩ := by rw [ha]; exact values_get k a ⟨i,hi''⟩
      rw [h]
  rw [he,hb,ratDot_values,ha,ratDot_values,cost,cost,Finset.mul_sum]
  exact sum_congr rfl fun e _ => by ring

/-- The native integer normal keeps precisely the central halfspace after
multiplication by the positive denominator product. The zero normal
is allowed only if the threshold set is empty. -/
theorem separateInteger_spec
    {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (j : ℕ) (hU : U.Nodup) (ht : Even T.card)
    (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) (c : IntPoint) (hc : c.2.length = m) :
    let a := RuntimeDirection.pack g v k T D U l w
    (separateInteger ((a,j),c) = none ∧ RawFeasible g k T U.toFinset l w a j (decodePoint c)) ∨
    (∃ h, separateInteger ((a,j),c) = some h ∧ h.length = m ∧
      ∀ x, RawFeasible g k T U.toFinset l w a j x →
        ratDot (h.map (fun (t : ℤ) => (t : ℚ))) x < ratDot (h.map (fun (t : ℤ) => (t : ℚ))) (decodePoint c)) := by
  dsimp only
  let a := RuntimeDirection.pack g v k T D U l w
  have hlen : (decodePoint c).length = m := by simpa [decodePoint] using hc
  rcases separate_raw_spec g v k T D U l w j hU ht hw (decodePoint c) hlen with ⟨h,hf⟩|⟨r,h,hs,hb,hv⟩
  · exact Or.inl ⟨by simp [separateInteger,h,a],hf⟩
  · right
    refine ⟨RuntimeActiveData.clearCosts r.1,by simp [separateInteger,h,a],?_,?_⟩
    · simpa [RuntimeActiveData.clearCosts,WTAP.Frontier.Active.clear] using hs
    · intro x hx
      have hxl : x.length = m := by obtain ⟨z,rfl,_⟩ := hx; simp
      rw [scaled_dot _ _ hs hxl,scaled_dot _ _ hs hlen]
      have hD : (0:ℚ) < WTAP.Frontier.scale r.1 := by exact_mod_cast (WTAP.Frontier.scale_spec r.1).1
      exact mul_lt_mul_of_pos_left ((hv x hx).trans_lt hb) hD

#print axioms separate_spec
#print axioms separateInteger_spec
#print axioms separateInteger_time
end PCTSP.RuntimeIntegerThreshold
