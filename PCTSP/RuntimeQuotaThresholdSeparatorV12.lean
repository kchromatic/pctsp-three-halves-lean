module

public import Mathlib.Data.List.GetD
public import PCTSP.QuotaIntegerThresholdV12
public import PCTSP.RuntimeThresholdSeparatorV12

@[expose] public section

/-! Native half-margin separation for supported varying quotas. The box and
odd-cut branches are unchanged; the binding region quota determines each
affine energy piece. -/
namespace PCTSP.RuntimeQuotaThresholdV12
open Finset Model RuntimeGraphOps
open RuntimeIntegerThreshold (threshold threshold_time decodePoint decodePoint_time IntPoint intPointEnc scaled_dot values_surj)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
abbrev QParams := RuntimeQuotaSeparator.Params
abbrev qParamsEnc := RuntimeQuotaSeparator.paramsEnc
abbrev Input := QParams × (ℕ × List ℚ)
abbrev inputEnc := encProd qParamsEnc (encProd encNat ratListEnc)
abbrev Row := List ℚ × ℚ
abbrev rowEnc := encProd ratListEnc encRat

def base (p : Input) : RuntimeIntegerThreshold.Input := (p.1.1,p.2)
def graph (p : Input) : Net := RuntimeIntegerThreshold.graph (base p)
def regions (p : Input) : List Mask := RuntimeIntegerThreshold.regions (base p)
def lengths (p : Input) : List ℚ := RuntimeIntegerThreshold.lengths (base p)
def tolls (p : Input) : List ℚ := RuntimeIntegerThreshold.tolls (base p)
def point (p : Input) : List ℚ := RuntimeIntegerThreshold.point (base p)
def boxKind (p : Input) (i : ℕ) : ℕ := RuntimeIntegerThreshold.boxKind (base p) i
def boxBad (p : Input) : Option ℕ := RuntimeIntegerThreshold.boxBad (base p)
def boxRow (p : Input) (i : ℕ) : Row := RuntimeIntegerThreshold.boxRow (base p) i
def checkOdd (p : Input) : Option RuntimeOddCut.Row := RuntimeIntegerThreshold.checkOdd (base p)
def oddRow (p : Input) (r : RuntimeOddCut.Row) : Row := RuntimeIntegerThreshold.oddRow (base p) r

def quotaAt (p : Input) (j : ℕ) : ℚ := p.1.2.getD j 0
def active (p : Input) (j : ℕ) : Bool :=
  decide (quotaAt p j < cutMass (graph p) ((regions p).getD j []) (point p))
def activeToll (p : Input) (j : ℕ) : ℚ := if active p j then (tolls p).getD j 0 else 0
def edgeToll (p : Input) (i j : ℕ) : ℚ :=
  if (cutMask (graph p) ((regions p).getD j [])).getD i false then activeToll p j else 0
def coeff (p : Input) (i : ℕ) : ℚ :=
  (lengths p).getD i 0 + ((List.range (regions p).length).map (edgeToll p i)).sum
def coeffs (p : Input) : List ℚ := (List.range (graph p).2.length).map (coeff p)
def offsetTerm (p : Input) (j : ℕ) : ℚ := activeToll p j * quotaAt p j
def offset (p : Input) : ℚ := ((List.range (regions p).length).map (offsetTerm p)).sum
def costRow (p : Input) : Row := (coeffs p,threshold p.1.1 p.2.1 + offset p)
def costBad (p : Input) : Bool := decide ((costRow p).2 < ratDot (costRow p).1 (point p))
def separate (p : Input) : Option Row :=
  if let some i := boxBad p then some (boxRow p i)
  else if let some r := checkOdd p then some (oddRow p r)
  else if costBad p then some (costRow p) else none

section Time
theorem base_time : ComputableInPolyTime base inputEnc RuntimeIntegerThreshold.inputEnc :=
  (fst qParamsEnc (encProd encNat ratListEnc)).fst'.prod (snd _ _)
theorem graph_time : ComputableInPolyTime graph inputEnc netEnc := RuntimeIntegerThreshold.graph_time.comp base_time
theorem regions_time : ComputableInPolyTime regions inputEnc (encList maskEnc) := RuntimeIntegerThreshold.regions_time.comp base_time
theorem lengths_time : ComputableInPolyTime lengths inputEnc ratListEnc := RuntimeIntegerThreshold.lengths_time.comp base_time
theorem tolls_time : ComputableInPolyTime tolls inputEnc ratListEnc := RuntimeIntegerThreshold.tolls_time.comp base_time
theorem point_time : ComputableInPolyTime point inputEnc ratListEnc := RuntimeIntegerThreshold.point_time.comp base_time
theorem boxBad_time : ComputableInPolyTime boxBad inputEnc (encSilentOption encUnary) :=
  RuntimeIntegerThreshold.boxBad_time.comp base_time
theorem boxRow_time : ComputableInPolyTime (fun x : Input × ℕ => boxRow x.1 x.2)
    (encProd inputEnc encUnary) rowEnc := by
  have hc : ComputableInPolyTime (fun x : Input × ℕ => (base x.1,x.2))
      (encProd inputEnc encUnary) (encProd RuntimeIntegerThreshold.inputEnc encUnary) :=
    (base_time.comp (fst inputEnc encUnary)).prod (snd inputEnc encUnary)
  exact (RuntimeIntegerThreshold.boxRow_time.comp hc).of_enc_eq (fun _ => rfl)
theorem checkOdd_time : ComputableInPolyTime checkOdd inputEnc (encSilentOption RuntimeOddCut.rowEnc) :=
  RuntimeIntegerThreshold.checkOdd_time.comp base_time
theorem oddRow_time : ComputableInPolyTime (fun x : Input × RuntimeOddCut.Row => oddRow x.1 x.2)
    (encProd inputEnc RuntimeOddCut.rowEnc) rowEnc :=
  RuntimeIntegerThreshold.oddRow_time.comp ((base_time.comp (fst _ _)).prod (snd _ _))
theorem quotaAt_time : ComputableInPolyTime (fun x : Input × ℕ => quotaAt x.1 x.2)
    (encProd inputEnc encUnary) encRat :=
  listGetDWithInput (fst inputEnc encUnary).fst'.snd' (snd inputEnc encUnary) (0:ℚ)
theorem active_time : ComputableInPolyTime (fun x : Input × ℕ => active x.1 x.2)
    (encProd inputEnc encUnary) encBool := by
  let p := fst inputEnc encUnary
  let i := snd inputEnc encUnary
  have c := cutMass_time.comp (((graph_time.comp p).prod (listGetDWithInput (regions_time.comp p) i [])).prod (point_time.comp p))
  exact rat_lt' quotaAt_time c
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
theorem offsetTerm_time : ComputableInPolyTime (fun x : Input × ℕ => offsetTerm x.1 x.2)
    (encProd inputEnc encUnary) encRat := rat_mul' activeToll_time quotaAt_time
theorem offset_time : ComputableInPolyTime offset inputEnc encRat :=
  rat_sum.comp (listTabulate ((length_list maskEnc).comp regions_time) offsetTerm_time)
theorem costRow_time : ComputableInPolyTime costRow inputEnc rowEnc := by
  let p := id' (encIn := inputEnc)
  exact coeffs_time.prod (rat_add' (threshold_time.comp (p.fst'.fst'.prod p.snd'.fst')) offset_time)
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
variable (Q : Finset V → ℕ)
variable (j : ℕ) (z : E → ℚ)
local notation "a" => RuntimeDirection.pack g v k T D U l w
local notation "params" => (a,U.map (fun C => (Q C:ℚ)))
local notation "p" => (params,(j,values k z))
local notation "H" => U.toFinset.filter (fun C => (Q C : ℚ) < mass z (g.cut C))
open RuntimeDiscountedSeparator (dot_unit dot_mask)

@[simp] theorem graph_pack : graph p = netPack g v k := rfl
@[simp] theorem lengths_pack : lengths p = values k l := rfl
@[simp] theorem regions_pack : regions p = U.map (mask v) := rfl
@[simp] theorem tolls_pack : tolls p = U.map w := rfl
@[simp] theorem point_pack : point p = values k z := rfl


theorem boxKind_pack (e : E) :
    boxKind p (k e).val = (if z e < 0 then 1 else if 2 < z e then 2 else 0) :=
  RuntimeIntegerThreshold.boxKind_pack g v k T D U l w j z e
theorem boxBad_spec :
    (boxBad p = none ∧ ∀ e, 0 ≤ z e ∧ z e ≤ 2) ∨
    (∃ e, boxBad p = some (k e).val ∧ (z e < 0 ∨ 2 < z e)) :=
  RuntimeIntegerThreshold.boxBad_spec g v k T D U l w j z
theorem checkOdd_spec (ht : Even T.card) (hz : ∀ e, 0 ≤ z e) :
    (checkOdd p = none ∧ ∀ S, oddCut T S → 1 ≤ mass z (g.cut S)) ∨
    (∃ S, checkOdd p = some ((true,false),0,mask v S) ∧ oddCut T S ∧ mass z (g.cut S) < 1) :=
  RuntimeIntegerThreshold.checkOdd_spec g v k T D U l w j z ht hz

theorem quotaAt_pack (i : ℕ) (hi : i < U.length) :
    quotaAt p i = (Q U[i] : ℚ) := by
  have hh : i < (U.map (fun C => (Q C:ℚ))).length := by simpa
  rw [quotaAt,List.getD_eq_getElem _ _ hh,List.getElem_map]
theorem activeToll_pack (i : ℕ) (hi : i < U.length) :
    activeToll p i = if (Q U[i] : ℚ) < mass z (g.cut U[i]) then w U[i] else 0 := by
  have hi₀ : i < (U.map (mask v)).length := by simpa using hi
  have hi₁ : i < (U.map w).length := by simpa using hi
  rw [activeToll,active,quotaAt_pack g v k T D U l w Q j z i hi,regions_pack,tolls_pack,graph_pack,point_pack,
    List.getD_eq_getElem _ _ hi₀,List.getD_eq_getElem _ _ hi₁,List.getElem_map,List.getElem_map,cutMass_mask]
  simp
theorem edgeToll_pack (e : E) (i : ℕ) (hi : i < U.length) :
    edgeToll p (k e).val i = if (Q U[i] : ℚ) < mass z (g.cut U[i]) ∧ e ∈ g.cut U[i] then w U[i] else 0 := by
  have hi₀ : i < (U.map (mask v)).length := by simpa using hi
  rw [edgeToll,regions_pack,graph_pack,List.getD_eq_getElem _ _ hi₀,List.getElem_map,cutMask_mask,mask_get,
    activeToll_pack g v k T D U l w Q j z i hi]
  by_cases hh : e ∈ g.cut U[i] <;> simp [hh]

theorem coeff_pack (hU : U.Nodup) (e : E) :
    coeff p (k e).val = Interpolation.tariff g l H w e := by
  unfold coeff
  rw [lengths_pack,values_get,regions_pack,List.length_map]
  have hlist : (List.range U.length).map (edgeToll p (k e).val) =
      U.map (fun C => if (Q C : ℚ) < mass z (g.cut C) ∧ e ∈ g.cut C then w C else 0) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.length_map,List.length_range] at hi
      simp only [List.getElem_map,List.getElem_range]
      exact edgeToll_pack g v k T D U l w Q j z e i hi
  rw [hlist,RuntimeDirection.sum_regions U _ hU]
  unfold Interpolation.tariff Second.load
  congr 1
  rw [sum_filter]
  exact sum_congr rfl fun C _ => by by_cases h : (Q C : ℚ) < mass z (g.cut C) <;> simp [h]

theorem coeffs_pack (hU : U.Nodup) :
    coeffs p = values k (Interpolation.tariff g l H w) := by
  unfold coeffs
  rw [graph_pack,netPack_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  rw [k.symm_apply_apply]
  exact coeff_pack g v k T D U l w Q j z hU e


theorem offset_pack (hU : U.Nodup) : offset p = ∑ C ∈ H,w C * Q C := by
  unfold offset
  rw [regions_pack,List.length_map]
  have hlist : (List.range U.length).map (offsetTerm p) =
      U.map (fun C => if (Q C : ℚ) < mass z (g.cut C) then w C * Q C else 0) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.length_map,List.length_range] at hi
      simp only [List.getElem_map,List.getElem_range]
      rw [offsetTerm,activeToll_pack g v k T D U l w Q j z i hi,quotaAt_pack g v k T D U l w Q j z i hi]
      split <;> simp
  rw [hlist,RuntimeDirection.sum_regions U _ hU,sum_filter]

/-- Every active affine piece is a global lower bound on energy. At the
query it is exactly equal to energy, even outside the [0,1] box. -/
theorem subgradient_bound (hU : U.Nodup) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (x : E → ℚ) :
    ratDot (coeffs p) (values k x) - offset p ≤ Quota.energy g l U.toFinset w (fun C => Q C) x := by
  rw [coeffs_pack g v k T D U l w Q j z hU,offset_pack g v k T D U l w Q j z hU,ratDot_values,
    Interpolation.cost_tariff,Quota.energy]
  have he : (∑ C ∈ H,w C * mass x (g.cut C)) - ∑ C ∈ H,w C * Q C =
      ∑ C ∈ H,w C * (mass x (g.cut C)-Q C) := by
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro C hC
    ring
  have hb : (∑ C ∈ H,w C * (mass x (g.cut C)-Q C)) ≤
      ∑ C ∈ U.toFinset,w C * max (mass x (g.cut C)-Q C) 0 := by
    rw [sum_filter]
    apply sum_le_sum
    intro C hC
    split
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw C hC)
    · exact mul_nonneg (hw C hC) (le_max_right _ _)
  linarith

theorem subgradient_exact (hU : U.Nodup) :
    ratDot (coeffs p) (values k z) - offset p = Quota.energy g l U.toFinset w (fun C => Q C) z := by
  rw [coeffs_pack g v k T D U l w Q j z hU,offset_pack g v k T D U l w Q j z hU,ratDot_values,
    Interpolation.cost_tariff,Quota.energy]
  have he : (∑ C ∈ H,w C * mass z (g.cut C)) - ∑ C ∈ H,w C * Q C =
      ∑ C ∈ H,w C * (mass z (g.cut C)-Q C) := by
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro C hC
    ring
  have hb : (∑ C ∈ H,w C * (mass z (g.cut C)-Q C)) =
      ∑ C ∈ U.toFinset,w C * max (mass z (g.cut C)-Q C) 0 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro C hC
    by_cases h : (Q C : ℚ) < mass z (g.cut C)
    · simp [h,max_eq_left (sub_nonneg.mpr h.le)]
    · simp [h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  linarith

/-- Strong separation at any rational query of the promised dimension. -/
theorem separate_spec (hU : U.Nodup) (ht : Even T.card)
    (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) :
    (separate p = none ∧ Feasible g T U.toFinset l w Q a j z) ∨
    (∃ row, separate p = some row ∧ row.1.length = m ∧
      row.2 < ratDot row.1 (values k z) ∧
      ∀ x, Feasible g T U.toFinset l w Q a j x → ratDot row.1 (values k x) ≤ row.2) := by
  rcases boxBad_spec g v k T D U l w Q j z with ⟨hb,hbox⟩|⟨e,hb,hbox⟩
  · rcases checkOdd_spec g v k T D U l w Q j z ht (fun e => (hbox e).1) with
      ⟨ho,hcut⟩|⟨S,ho,hodd,hbad⟩
    · by_cases hc : costBad p = true
      · right
        refine ⟨costRow p,by simp [separate,hb,ho,hc],?_,?_,?_⟩
        · simp [costRow,coeffs,graph_pack,RuntimeIntegerThreshold.graph_pack]
        · exact of_decide_eq_true hc
        · intro x hx
          have hb := subgradient_bound g v k T D U l w Q j z hU hw x
          change ratDot (coeffs p) (values k x) ≤ threshold a j + offset p
          linarith [hx.2.2]
      · left
        refine ⟨by simp [separate,hb,ho,hc],⟨fun e => (hbox e).1,hcut⟩,fun e => (hbox e).2,?_⟩
        have hbad : ratDot (coeffs p) (values k z) ≤ threshold a j + offset p := by
          exact le_of_not_gt (fun h => hc (decide_eq_true h))
        have he := subgradient_exact g v k T D U l w Q j z hU
        linarith
    · right
      refine ⟨oddRow p ((true,false),0,mask v S),by simp [separate,hb,ho],?_,?_,?_⟩
      · simp [oddRow,RuntimeIntegerThreshold.oddRow,base,RuntimeDiscountedSeparator.maskVec,graph_pack,RuntimeIntegerThreshold.graph_pack,cutMask_mask]
      · simp [oddRow,RuntimeIntegerThreshold.oddRow,base,graph_pack,RuntimeIntegerThreshold.graph_pack,cutMask_mask,dot_mask]
        linarith
      · intro x hx
        have hh := hx.1.2 S hodd
        simp [oddRow,RuntimeIntegerThreshold.oddRow,base,graph_pack,RuntimeIntegerThreshold.graph_pack,cutMask_mask,dot_mask]
        linarith
  · right
    refine ⟨boxRow p (k e).val,by simp [separate,hb],?_,?_,?_⟩
    · unfold boxRow RuntimeIntegerThreshold.boxRow
      split <;> simp [base,RuntimeDiscountedSeparator.unitVec,RuntimeIntegerThreshold.graph_pack]
    · rcases hbox with h|h
      · simp [boxRow,RuntimeIntegerThreshold.boxRow,base,RuntimeIntegerThreshold.boxKind_pack g v k T D U l w j z e,h,graph_pack,RuntimeIntegerThreshold.graph_pack,dot_unit]
      · have hh : ¬ z e < 0 := by linarith
        simp [boxRow,RuntimeIntegerThreshold.boxRow,base,RuntimeIntegerThreshold.boxKind_pack g v k T D U l w j z e,hh,h,graph_pack,RuntimeIntegerThreshold.graph_pack,dot_unit,h]
    · intro x hx
      rcases hbox with h|h
      · have hh := hx.1.1 e
        simp [boxRow,RuntimeIntegerThreshold.boxRow,base,RuntimeIntegerThreshold.boxKind_pack g v k T D U l w j z e,h,graph_pack,RuntimeIntegerThreshold.graph_pack,dot_unit]
        linarith
      · have hh : ¬ z e < 0 := by linarith
        simp [boxRow,RuntimeIntegerThreshold.boxRow,base,RuntimeIntegerThreshold.boxKind_pack g v k T D U l w j z e,hh,h,graph_pack,RuntimeIntegerThreshold.graph_pack,dot_unit,hx.2.1 e]

/-- Lift the typed specification to the actual query list. -/
theorem separate_raw_spec (hU : U.Nodup) (ht : Even T.card)
    (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) (q : List ℚ) (hq : q.length = m) :
    (separate (params,(j,q)) = none ∧ RawFeasible g k T U.toFinset l w Q a j q) ∨
    (∃ row, separate (params,(j,q)) = some row ∧ row.1.length = m ∧
      row.2 < ratDot row.1 q ∧
      ∀ x, RawFeasible g k T U.toFinset l w Q a j x → ratDot row.1 x ≤ row.2) := by
  obtain ⟨z,rfl⟩ := values_surj k hq
  rcases separate_spec g v k T D U l w Q j z hU ht hw with ⟨h,hf⟩|⟨r,h,hs,hb,hv⟩
  · exact Or.inl ⟨h,z,rfl,hf⟩
  · right
    refine ⟨r,h,hs,hb,?_⟩
    rintro x ⟨x',rfl,hx⟩
    exact hv x' hx

end Typed

abbrev intInputEnc := encProd (encProd qParamsEnc encNat) intPointEnc
def separateInteger (b : (QParams × ℕ) × IntPoint) : Option (List ℤ) :=
  (separate (b.1.1,(b.1.2,decodePoint b.2))).map fun row => RuntimeActiveData.clearCosts row.1

theorem separateInteger_time : ComputableInPolyTime separateInteger intInputEnc (encOption (encList encIntBin)) := by
  let b := id' (encIn := intInputEnc)
  have f := separate_time.comp (b.fst'.fst'.prod (b.fst'.snd'.prod (decodePoint_time.comp b.snd')))
  let x := optionGetDWithInput f (const ([],0))
  exact ((optionIsSome f).ite ((optionSome (encList encIntBin)).comp (RuntimeActiveData.clearCosts_time.comp x.fst'))
    (const none)).of_enc_eq (by intro b; cases h : separate (b.1.1,(b.1.2,decodePoint b.2)) <;>
      simp [separateInteger,h,Function.comp_apply])


/-- The native integer normal keeps precisely the central halfspace after
multiplication by the positive denominator product. The zero normal
is allowed only if the threshold set is empty. -/
theorem separateInteger_spec
    {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
    (Q : Finset V → ℕ) (j : ℕ) (hU : U.Nodup) (ht : Even T.card)
    (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) (c : IntPoint) (hc : c.2.length = m) :
    let a := RuntimeDirection.pack g v k T D U l w
    (separateInteger (((a,U.map (fun C => (Q C:ℚ))),j),c) = none ∧ RawFeasible g k T U.toFinset l w Q a j (decodePoint c)) ∨
    (∃ h, separateInteger (((a,U.map (fun C => (Q C:ℚ))),j),c) = some h ∧ h.length = m ∧
      ∀ x, RawFeasible g k T U.toFinset l w Q a j x →
        ratDot (h.map (fun (t : ℤ) => (t : ℚ))) x < ratDot (h.map (fun (t : ℤ) => (t : ℚ))) (decodePoint c)) := by
  dsimp only
  let a := RuntimeDirection.pack g v k T D U l w
  have hlen : (decodePoint c).length = m := by simpa [decodePoint] using hc
  rcases separate_raw_spec g v k T D U l w Q j hU ht hw (decodePoint c) hlen with ⟨h,hf⟩|⟨r,h,hs,hb,hv⟩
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
end PCTSP.RuntimeQuotaThresholdV12
