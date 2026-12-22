module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeDiscountedRowsSpecV10
public import PCTSP.MultiPortSizeV6

@[expose] public section

/-! Native strong separation for the bounded arbitrary-quota epigraph.
Caps arrive as exact binary rationals (integer even caps are a special case).
Reuse the certified odd-cut separator, box and objective rows; only the
right-hand side of the regional cut row changes. -/
namespace PCTSP.RuntimeQuotaSeparator
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
open RuntimeDiscountedSeparator (Primal Row LinearRow rowEnc linearRowEnc accepts)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

abbrev Input := RuntimeDiscountedSeparator.Input × List ℚ
abbrev inputEnc := encProd RuntimeDiscountedSeparator.inputEnc ratListEnc

def capAt (p : Input) (i : ℕ) : ℚ := p.2.getD i 0
def regionKind (p : Input) (i : ℕ) : ℕ :=
  let s := (RuntimeDiscountedSeparator.slackPoint p.1).getD i 0
  if s < 0 then 1 else if (RuntimeDiscountedSeparator.graph p.1).2.length < s then 2
  else if s < RuntimeDiscountedSeparator.cutAt p.1 i - capAt p i then 3 else 0
def findRegion (p : Input) : Option ℕ :=
  (List.range (RuntimeDiscountedSeparator.regions p.1).length).find? fun i => regionKind p i != 0
def checkExplicit (p : Input) : Option Row :=
  if let some i := findRegion p then some (.inr (regionKind p i,i))
  else if RuntimeDiscountedSeparator.threshold p.1 < RuntimeDiscountedSeparator.objective p.1
    then some (.inr (4,0)) else none
def separate (p : Input) : Option Row :=
  if let some r := RuntimeDiscountedSeparator.checkOdd p.1 then some (.inl r) else checkExplicit p

def linearRow (p : Input) (r : Row) : LinearRow :=
  let row := RuntimeDiscountedSeparator.linearRow p.1 r
  match r with
  | .inl _ => row
  | .inr (j,i) => if j = 3 then (row.1,capAt p i) else row

def separateLinear (p : Input) : Option LinearRow := (separate p).map (linearRow p)

section Time
open RuntimeDiscountedSeparator

theorem capAt_time : ComputableInPolyTime (fun x : Input × ℕ => capAt x.1 x.2)
    (encProd inputEnc encUnary) encRat :=
  listGetDWithInput (fst _ _).snd' (snd _ _) 0

theorem regionKind_time : ComputableInPolyTime (fun p : Input × ℕ => regionKind p.1 p.2)
    (encProd inputEnc encUnary) encUnary := by
  let p := (fst inputEnc encUnary).fst'
  let i := snd inputEnc encUnary
  let s := listGetDWithInput (slackPoint_time.comp p) i (0:ℚ)
  let m := (rat_natCast.comp unary_to_binary).comp ((length_list edgeEnc).comp (graph_time.comp p).snd')
  exact (rat_lt' s (const 0)).ite (const 1) ((rat_lt' m s).ite (const 2)
    ((rat_lt' s (rat_sub' (cutAt_time.comp (p.prod i)) capAt_time)).ite (const 3) (const 0)))

theorem findRegion_time : ComputableInPolyTime findRegion inputEnc (encSilentOption encUnary) := by
  have t := range.comp ((length_list maskEnc).comp (regions_time.comp (fst RuntimeDiscountedSeparator.inputEnc ratListEnc)))
  exact findWithInput t (bool_not.comp (regionKind_time.decide_eq' (const 0)))

theorem checkExplicit_time : ComputableInPolyTime checkExplicit inputEnc (encSilentOption rowEnc) := by
  let r := optionGetDWithInput findRegion_time (const 0)
  let mk := (optionSome rowEnc).comp (sumInr RuntimeOddCut.rowEnc (encProd encUnary encUnary))
  let good := mk.comp ((regionKind_time.comp (id'.prod r)).prod r)
  refine ((optionIsSome findRegion_time).ite good
    ((rat_lt' (threshold_time.comp (fst _ _)) (objective_time.comp (fst _ _))).ite
    (const (some (.inr (4,0)))) (const none))).of_enc_eq ?_
  intro x
  cases e : findRegion x <;> simp [checkExplicit,Function.comp_apply,e]

theorem separate_time : ComputableInPolyTime separate inputEnc (encSilentOption rowEnc) := by
  have co := checkOdd_time.comp (fst RuntimeDiscountedSeparator.inputEnc ratListEnc)
  let r := optionGetDWithInput co (const ((false,false),0,[]))
  let mk := (optionSome rowEnc).comp (sumInl RuntimeOddCut.rowEnc (encProd encUnary encUnary))
  refine ((optionIsSome co).ite (mk.comp r) checkExplicit_time).of_enc_eq ?_
  intro x
  cases e : checkOdd x.1 <;> simp [separate,Function.comp_apply,e]

def capIndex : Row → Option ℕ :=
  Sum.elim (fun _ => none) (fun r => if r.1 = 3 then some r.2 else none)

theorem capIndex_time : ComputableInPolyTime capIndex rowEnc (encSilentOption encUnary) := by
  let t := id' (encIn := encProd encUnary encUnary)
  exact sumElim (const none)
    (((t.fst'.decide_eq' (const 3)).ite ((optionSome encUnary).comp t.snd') (const none)).of_enc_eq
      (fun p => by simp [Function.comp_apply]))

theorem linearRow_time : ComputableInPolyTime (fun x : Input × Row => linearRow x.1 x.2)
    (encProd inputEnc rowEnc) linearRowEnc := by
  have base := RuntimeDiscountedSeparator.linearRow_time.comp ((fst inputEnc rowEnc).fst'.prod (snd _ _))
  have c := capIndex_time.comp (snd inputEnc rowEnc)
  have i := optionGetDWithInput c (const 0)
  have cap := capAt_time.comp ((fst inputEnc rowEnc).prod i)
  apply ((optionIsSome c).ite (base.fst'.prod cap) base).of_enc_eq
  rintro ⟨p,r⟩
  cases r with
  | inl r => simp [linearRow,capIndex,Function.comp_apply]
  | inr r =>
    rcases r with ⟨j,i⟩
    by_cases h : j = 3 <;> simp [linearRow,capIndex,Function.comp_apply,h]

theorem separateLinear_time : ComputableInPolyTime separateLinear inputEnc (encSilentOption linearRowEnc) := by
  let r := optionGetDWithInput separate_time (const (.inl ((false,false),0,[])))
  exact ((optionIsSome separate_time).ite
    ((optionSome linearRowEnc).comp (linearRow_time.comp (id'.prod r))) (const none)).of_enc_eq
    (fun p => by cases h : separate p <;> simp [separateLinear,h,Function.comp_apply])
end Time



section Semantics
open RuntimeDiscountedSeparator
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w q : Finset V → ℚ)
variable (z : E → ℚ) (s : Finset V → ℚ) (b : ℚ)

def pack : Input := (RuntimeDiscountedSeparator.pack g v k T D U l w z s b,U.map q)
local notation "p" => pack g v k T D U l w q z s b
local notation "point" => (values k z,U.map s)

def Feasible : Prop :=
  Interpolation.admissible g T z ∧
  ∀ C ∈ U.toFinset, 0 ≤ s C ∧ s C ≤ Fintype.card E ∧ mass z (g.cut C)-q C ≤ s C

theorem capAt_pack (i : ℕ) (hi : i < U.length) : capAt p i = q U[i] := by
  change (U.map q).getD i 0 = q U[i]
  rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map]

theorem regionKind_pack (i : ℕ) (hi : i < U.length) :
    regionKind p i = (if s U[i] < 0 then 1 else if (Fintype.card E : ℚ) < s U[i] then 2
      else if s U[i] < mass z (g.cut U[i])-q U[i] then 3 else 0) := by
  have hlen : i < (U.map s).length := by simpa using hi
  rw [regionKind,capAt_pack g v k T D U l w q z s b i hi]
  simp only [pack,slackPoint_pack,graph_pack,netPack_length,List.getD_eq_getElem _ _ hlen,List.getElem_map,
    cutAt_pack g v k T D U l w z s b i hi,Fintype.card_congr k,Fintype.card_fin]

theorem checkExplicit_spec (hU : U.Nodup) :
  (checkExplicit p = none ∧ (∀ C ∈ U.toFinset, 0 ≤ s C ∧ s C ≤ Fintype.card E ∧ mass z (g.cut C)-q C ≤ s C) ∧
      EpigraphV6.val l U.toFinset w z s ≤ b) ∨
    (∃ i : Fin U.length, checkExplicit p = some (.inr (1,i.val)) ∧ s U[i] < 0) ∨
    (∃ i : Fin U.length, checkExplicit p = some (.inr (2,i.val)) ∧ (Fintype.card E:ℚ) < s U[i]) ∨
    (∃ i : Fin U.length, checkExplicit p = some (.inr (3,i.val)) ∧ s U[i] < mass z (g.cut U[i])-q U[i]) ∨
    (checkExplicit p = some (.inr (4,0)) ∧ b < EpigraphV6.val l U.toFinset w z s) := by
  cases hf : findRegion p with
  | none =>
    by_cases h : b < EpigraphV6.val l U.toFinset w z s
    · right; right; right; right
      exact ⟨by simp [checkExplicit,hf,show RuntimeDiscountedSeparator.objective p.1 = EpigraphV6.val l U.toFinset w z s from objective_pack g v k T D U l w z s b hU,show RuntimeDiscountedSeparator.threshold p.1 = b from rfl,h],h⟩
    · left
      refine ⟨by simp [checkExplicit,hf,show RuntimeDiscountedSeparator.objective p.1 = EpigraphV6.val l U.toFinset w z s from objective_pack g v k T D U l w z s b hU,show RuntimeDiscountedSeparator.threshold p.1 = b from rfl,h],?_,le_of_not_gt h⟩
      intro C hC
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hC)
      have hn := List.find?_eq_none.mp hf i (by simp [pack,regions_pack,hi])
      have he : regionKind p i = 0 := by simpa using hn
      rw [regionKind_pack g v k T D U l w q z s b i hi] at he
      by_cases h₁ : s U[i] < 0
      · simp [h₁] at he
      · by_cases h₂ : (Fintype.card E:ℚ) < s U[i]
        · simp [h₁,h₂] at he
        · by_cases h₃ : s U[i] < mass z (g.cut U[i])-q U[i]
          · simp [h₁,h₂,h₃] at he
          · exact ⟨le_of_not_gt h₁,le_of_not_gt h₂,le_of_not_gt h₃⟩
  | some i =>
    have hi : i < U.length := by simpa [pack,regions_pack] using List.mem_of_find?_eq_some hf
    have hb := List.find?_some hf
    have hn : regionKind p i ≠ 0 := by simpa using hb
    have hr := regionKind_pack g v k T D U l w q z s b i hi
    by_cases h₁ : s U[i] < 0
    · right; left
      refine ⟨⟨i,hi⟩,?_,h₁⟩
      simp [checkExplicit,hf,hr,h₁]
    · by_cases h₂ : (Fintype.card E:ℚ) < s U[i]
      · right; right; left
        refine ⟨⟨i,hi⟩,?_,h₂⟩
        simp [checkExplicit,hf,hr,h₁,h₂]
      · by_cases h₃ : s U[i] < mass z (g.cut U[i])-q U[i]
        · right; right; right; left
          refine ⟨⟨i,hi⟩,?_,h₃⟩
          simp [checkExplicit,hf,hr,h₁,h₂,h₃]
        · exact False.elim (hn (by simp [hr,h₁,h₂,h₃]))

/-- Every violation code corresponds to an actual inequality of the
bounded epigraph with objective upper bound. `none` is exact feasibility. -/
theorem separate_spec (hU : U.Nodup) (ht : Even T.card) :
  (separate p = none ∧ Feasible g T U q z s ∧ EpigraphV6.val l U.toFinset w z s ≤ b) ∨
    (∃ e, separate p = some (.inl ((false,false),(k e).val,[])) ∧ z e < 0) ∨
    (∃ e, separate p = some (.inl ((false,true),(k e).val,[])) ∧ 1 < z e) ∨
    (∃ S, separate p = some (.inl ((true,false),0,mask v S)) ∧ oddCut T S ∧ mass z (g.cut S) < 1) ∨
    (∃ i : Fin U.length, separate p = some (.inr (1,i.val)) ∧ s U[i] < 0) ∨
    (∃ i : Fin U.length, separate p = some (.inr (2,i.val)) ∧ (Fintype.card E:ℚ) < s U[i]) ∨
    (∃ i : Fin U.length, separate p = some (.inr (3,i.val)) ∧ s U[i] < mass z (g.cut U[i])-q U[i]) ∨
    (separate p = some (.inr (4,0)) ∧ b < EpigraphV6.val l U.toFinset w z s) := by
  rcases checkOdd_spec g v k T D U l w z s b ht with ⟨h0,hv⟩|⟨e,hr,he⟩|⟨e,hr,he⟩|⟨S,hr,ho,hc⟩
  · change RuntimeDiscountedSeparator.checkOdd p.1 = none at h0
    simp only [separate,h0]
    rcases checkExplicit_spec g v k T D U l w q z s b hU with ⟨hr,hs,hb⟩|⟨i,hr,h⟩|⟨i,hr,h⟩|⟨i,hr,h⟩|⟨hr,h⟩
    · exact Or.inl ⟨hr,⟨hv,hs⟩,hb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hr,h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hr,h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hr,h⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr,h⟩))))))
  · right; left; exact ⟨e,by simp [separate,pack,hr],he⟩
  · right; right; left; exact ⟨e,by simp [separate,pack,hr],he⟩
  · right; right; right; left; exact ⟨S,by simp [separate,pack,hr],ho,hc⟩



theorem boxLower_accept (e : E) :
    accepts (linearRow p (.inl ((false,false),(k e).val,[]))) point ↔ 0 ≤ z e := by
  simpa [linearRow,pack] using RuntimeDiscountedSeparator.boxLower_accept g v k T D U l w z s b e

theorem boxUpper_accept (e : E) :
    accepts (linearRow p (.inl ((false,true),(k e).val,[]))) point ↔ z e ≤ 1 := by
  simpa [linearRow,pack] using RuntimeDiscountedSeparator.boxUpper_accept g v k T D U l w z s b e

theorem odd_accept (S : Finset V) :
    accepts (linearRow p (.inl ((true,false),0,mask v S))) point ↔ 1 ≤ mass z (g.cut S) := by
  simpa [linearRow,pack] using RuntimeDiscountedSeparator.odd_accept g v k T D U l w z s b S

theorem slackLower_accept (i : Fin U.length) :
    accepts (linearRow p (.inr (1,i.val))) point ↔ 0 ≤ s U[i] := by
  simpa [linearRow,pack] using RuntimeDiscountedSeparator.slackLower_accept g v k T D U l w z s b i

theorem slackUpper_accept (i : Fin U.length) :
    accepts (linearRow p (.inr (2,i.val))) point ↔ s U[i] ≤ Fintype.card E := by
  simpa [linearRow,pack] using RuntimeDiscountedSeparator.slackUpper_accept g v k T D U l w z s b i

theorem objective_accept (hU : U.Nodup) :
    accepts (linearRow p (.inr (4,0))) point ↔ EpigraphV6.val l U.toFinset w z s ≤ b := by
  simpa [linearRow,pack] using RuntimeDiscountedSeparator.objective_accept g v k T D U l w z s b hU

theorem slackCut_accept (i : Fin U.length) :
    accepts (linearRow p (.inr (3,i.val))) point ↔ mass z (g.cut U[i])-q U[i] ≤ s U[i] := by
  have hi : i.val < (U.map (mask v)).length := by simp
  simp only [linearRow,show (3:ℕ) = 3 by rfl,ite_true,RuntimeDiscountedSeparator.linearRow,Sum.elim_inr,explicitRow,graph_pack,regions_pack,netPack_length,List.length_map,
    show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,ite_false,ite_true,accepts,
    List.getD_eq_getElem _ _ hi,List.getElem_map,cutMask_mask,dot_mask,map_slacks U s,capAt_pack g v k T D U l w q z s b i.val i.isLt,pack]
  rw [dot_slack_unit U s i]
  rw [show capAt (RuntimeDiscountedSeparator.pack g v k T D U l w z s b,U.map q) i.val = q U[i] from capAt_pack g v k T D U l w q z s b i.val i.isLt]
  change 1 * mass z (g.cut U[i]) + (-1) * s U[i] ≤ q U[i] ↔ mass z (g.cut U[i])-q U[i] ≤ s U[i]
  constructor <;> intro h <;> linarith


theorem linearRow_repoint (z' : E → ℚ) (s' : Finset V → ℚ) (r : Row) :
    linearRow p r = linearRow (pack g v k T D U l w q z' s' b) r := by
  cases r with
  | inl a => rfl
  | inr a => rcases a with ⟨j,i⟩; rfl

theorem separateLinear_spec (hU : U.Nodup) (ht : Even T.card) :
    (separateLinear p = none ∧ Feasible g T U q z s ∧ EpigraphV6.val l U.toFinset w z s ≤ b) ∨
    (∃ row, separateLinear p = some row ∧ ¬ accepts row point ∧
      ∀ z' s', Feasible g T U q z' s' → EpigraphV6.val l U.toFinset w z' s' ≤ b →
        accepts row (values k z', U.map s')) := by
  rcases separate_spec g v k T D U l w q z s b hU ht with h|h|h|h|h|h|h|h
  · left
    exact ⟨by simp [separateLinear,h.1],h.2⟩
  · obtain ⟨e,hr,he⟩ := h
    right
    refine ⟨_,by simp [separateLinear,hr],fun hh => (not_le_of_gt he) ((boxLower_accept g v k T D U l w q z s b e).mp hh),?_⟩
    intro z' s' hf hb
    rw [linearRow_repoint g v k T D U l w q z s b z' s']
    exact (boxLower_accept g v k T D U l w q z' s' b e).mpr (hf.1.1 e).1
  · obtain ⟨e,hr,he⟩ := h
    right
    refine ⟨_,by simp [separateLinear,hr],fun hh => (not_le_of_gt he) ((boxUpper_accept g v k T D U l w q z s b e).mp hh),?_⟩
    intro z' s' hf hb
    rw [linearRow_repoint g v k T D U l w q z s b z' s']
    exact (boxUpper_accept g v k T D U l w q z' s' b e).mpr (hf.1.1 e).2
  · obtain ⟨S,hr,ho,hc⟩ := h
    right
    refine ⟨_,by simp [separateLinear,hr],fun hh => (not_le_of_gt hc) ((odd_accept g v k T D U l w q z s b S).mp hh),?_⟩
    intro z' s' hf hb
    rw [linearRow_repoint g v k T D U l w q z s b z' s']
    exact (odd_accept g v k T D U l w q z' s' b S).mpr (hf.1.2 S ho)
  · obtain ⟨i,hr,he⟩ := h
    right
    refine ⟨_,by simp [separateLinear,hr],fun hh => (not_le_of_gt he) ((slackLower_accept g v k T D U l w q z s b i).mp hh),?_⟩
    intro z' s' hf hb
    rw [linearRow_repoint g v k T D U l w q z s b z' s']
    exact (slackLower_accept g v k T D U l w q z' s' b i).mpr (hf.2 U[i] (List.mem_toFinset.mpr (List.getElem_mem i.isLt))).1
  · obtain ⟨i,hr,he⟩ := h
    right
    refine ⟨_,by simp [separateLinear,hr],fun hh => (not_le_of_gt he) ((slackUpper_accept g v k T D U l w q z s b i).mp hh),?_⟩
    intro z' s' hf hb
    rw [linearRow_repoint g v k T D U l w q z s b z' s']
    exact (slackUpper_accept g v k T D U l w q z' s' b i).mpr (hf.2 U[i] (List.mem_toFinset.mpr (List.getElem_mem i.isLt))).2.1
  · obtain ⟨i,hr,he⟩ := h
    right
    refine ⟨linearRow p (.inr (3,i.val)),by simp [separateLinear,hr],?_ ,?_⟩
    · intro hh
      have hh' := (slackCut_accept g v k T D U l w q z s b i).mp hh
      exact (not_le_of_gt he) hh'
    · intro z' s' hf hb
      rw [linearRow_repoint g v k T D U l w q z s b z' s']
      exact (slackCut_accept g v k T D U l w q z' s' b i).mpr (hf.2 U[i] (List.mem_toFinset.mpr (List.getElem_mem i.isLt))).2.2
  · obtain ⟨hr,he⟩ := h
    right
    refine ⟨_,by simp [separateLinear,hr],fun hh => (not_le_of_gt he) ((objective_accept g v k T D U l w q z s b hU).mp hh),?_⟩
    intro z' s' hf hb
    rw [linearRow_repoint g v k T D U l w q z s b z' s']
    exact (objective_accept g v k T D U l w q z' s' b hU).mpr hb


#print axioms separate_spec
#print axioms separateLinear_spec
end Semantics
end PCTSP.RuntimeQuotaSeparator
