module

public import PCTSP.RuntimeGrowthTapeDefsV9

@[expose] public section

namespace PCTSP.RuntimeGrowthTape
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open PCTSP.RuntimeGraphOps
set_option maxHeartbeats 900000

-- Component and event data are never materialized by enumerating the powerset.
theorem n_time : ComputableInPolyTime n inputEnc encUnary := (id' (encIn := inputEnc)).fst'.fst'.fst'.fst'
theorem m_time : ComputableInPolyTime m inputEnc encUnary :=
  (length_list edgeEnc).comp (id' (encIn := inputEnc)).fst'.fst'.fst'.snd'
theorem single_time : ComputableInPolyTime (fun z : ℕ × ℕ => single z.1 z.2)
    (encProd encUnary encUnary) maskEnc := by
  let x := id' (encIn := encProd (encProd encUnary encUnary) encUnary)
  exact listTabulate (fst _ _) (x.fst'.snd'.decide_eq' x.snd')
theorem cross_time : ComputableInPolyTime (fun z : (Input × Mask) × ℕ => cross z.1.1 z.1.2 z.2)
    (encProd (encProd inputEnc maskEnc) encUnary) encBool := by
  let z := id' (encIn := encProd (encProd inputEnc maskEnc) encUnary)
  have e := (record_time.comp (z.fst'.fst'.fst'.fst'.fst'.prod z.snd')).fst'
  have a := listGetDWithInput z.fst'.snd' e.fst' false
  have b := listGetDWithInput z.fst'.snd' e.snd' false
  exact bool_not.comp (a.decide_eq' b)
theorem zeroRow_time : ComputableInPolyTime (fun z : Input × Mask => zeroRow z.1 z.2)
    (encProd inputEnc maskEnc) rowEnc := by
  let x := id' (encIn := encProd inputEnc maskEnc)
  exact (x.snd'.prod (const true)).prod ((const 0).prod
    ((const 0).prod (replicate (n_time.comp x.fst') (const (encOut := encRat) 0))))
theorem initial_time : ComputableInPolyTime initial inputEnc stateEnc := by
  let z := id' (encIn := inputEnc)
  let x := id' (encIn := encProd inputEnc encUnary)
  have nonbase := bool_not.comp (listGetDWithInput x.fst'.fst'.fst'.snd' x.snd' false)
  have vs := filterWithInput (test := fun (p : Input) (i : ℕ) => !(p.1.1.2.getD i false)) (range.comp n_time) (by exact nonbase)
  have tail := mapWithInput (f := fun p i => zeroRow p (single (n p) i)) vs (zeroRow_time.comp (x.fst'.prod
    (single_time.comp ((n_time.comp x.fst').prod x.snd'))))
  have hd := zeroRow_time.comp (z.prod z.fst'.fst'.snd')
  exact (((cons rowEnc).comp (hd.prod tail)).prod (const [])).prod (const false)
theorem spent_time : ComputableInPolyTime (fun z : Current × ℕ => spent z.1 z.2)
    (encProd currentEnc encUnary) encRat := by
  let x := id' (encIn := encProd (encProd currentEnc encUnary) rowEnc)
  exact rat_sum.comp (mapWithInput (fst _ _).snd'.fst'.fst'
    (listGetDWithInput x.snd'.snd'.snd'.snd' x.fst'.snd' (0:ℚ)))
theorem load_time : ComputableInPolyTime (fun z : Current × ℕ => load z.1 z.2)
    (encProd currentEnc encUnary) encRat := by
  let x := id' (encIn := encProd (encProd currentEnc encUnary) rowEnc)
  have cut : ComputableInPolyTime (fun z : (Current × ℕ) × Row => cross z.1.1.1 (region z.2) z.1.2)
      (encProd (encProd currentEnc encUnary) rowEnc) encBool :=
    cross_time.comp ((x.fst'.fst'.fst'.prod x.snd'.fst'.fst').prod x.fst'.snd')
  have term : ComputableInPolyTime (fun z : (Current × ℕ) × Row =>
      if cross z.1.1.1 (region z.2) z.1.2 then grow z.2 else 0)
      (encProd (encProd currentEnc encUnary) rowEnc) encRat :=
    cut.ite x.snd'.snd'.snd'.fst' (const 0)
  exact rat_sum.comp (mapWithInput (encIn := encProd currentEnc encUnary) (f := fun z r => if cross z.1.1 (region r) z.2 then grow r else 0)
    (fst currentEnc encUnary).snd'.fst'.fst' term)
theorem separated_time : ComputableInPolyTime (fun z : Current × ℕ => separated z.1 z.2)
    (encProd currentEnc encUnary) encBool := by
  let x := id' (encIn := encProd (encProd currentEnc encUnary) rowEnc)
  have cut : ComputableInPolyTime (fun z : (Current × ℕ) × Row => cross z.1.1.1 (region z.2) z.1.2)
      (encProd (encProd currentEnc encUnary) rowEnc) encBool :=
    cross_time.comp ((x.fst'.fst'.fst'.prod x.snd'.fst'.fst').prod x.fst'.snd')
  have term : ComputableInPolyTime (fun z : (Current × ℕ) × Row =>
      live z.2 && cross z.1.1.1 (region z.2) z.1.2)
      (encProd (encProd currentEnc encUnary) rowEnc) encBool :=
    bool_and.comp (x.snd'.fst'.snd'.prod cut)
  exact anyWithInput (test := fun (z : Current × ℕ) (r : Row) => live r && cross z.1.1 (region r) z.2)
    (fst currentEnc encUnary).snd'.fst'.fst' term
theorem payer_time : ComputableInPolyTime (fun z : Current × Row => payer z.1 z.2)
    (encProd currentEnc rowEnc) (encSilentOption encUnary) := by
  let x := id' (encIn := encProd (encProd currentEnc rowEnc) encUnary)
  have v := listGetDWithInput x.fst'.snd'.fst'.fst' x.snd' false
  have β : ComputableInPolyTime (fun z : (Current × Row) × ℕ => z.1.1.1.2.2.getD z.2 0)
      (encProd (encProd currentEnc rowEnc) encUnary) encRat :=
    listGetDWithInput x.fst'.fst'.fst'.snd'.snd' x.snd' (0:ℚ)
  have sl := rat_lt' (spent_time.comp (x.fst'.fst'.prod x.snd')) β
  have term : ComputableInPolyTime (fun z : (Current × Row) × ℕ =>
      (region z.1.2).getD z.2 false && decide (spent z.1.1 z.2 < z.1.1.1.2.2.getD z.2 0))
      (encProd (encProd currentEnc rowEnc) encUnary) encBool :=
    bool_and.comp (v.prod sl)
  exact findWithInput (test := fun (z : Current × Row) (i : ℕ) =>
    (region z.2).getD i false && decide (spent z.1 i < z.1.1.2.2.getD i 0))
    (range.comp (n_time.comp (fst currentEnc rowEnc).fst')) term
theorem debit_time : ComputableInPolyTime (fun z : Current × Row => debit z.1 z.2)
    (encProd currentEnc rowEnc) encBool := by
  let x := id' (encIn := encProd currentEnc rowEnc)
  exact bool_and.comp (x.snd'.fst'.snd'.prod
    (maskDisjoint_time.comp (x.snd'.fst'.fst'.prod x.fst'.fst'.fst'.fst'.snd')))
theorem payChoice_time : ComputableInPolyTime (fun z : Current × Row => payChoice z.1 z.2)
    (encProd currentEnc rowEnc) (encSilentOption encUnary) :=
  debit_time.ite payer_time (const none)
theorem active_time : ComputableInPolyTime (fun z : Current × Row => active z.1 z.2)
    (encProd currentEnc rowEnc) encBool := by
  let x := id' (encIn := encProd currentEnc rowEnc)
  have d := bool_not.comp (maskDisjoint_time.comp (x.snd'.fst'.fst'.prod x.fst'.fst'.fst'.fst'.snd'))
  have g := bool_and.comp ((bool_and.comp (x.snd'.fst'.snd'.prod d)).prod x.fst'.fst'.fst'.snd')
  exact bool_or.comp ((optionIsSome payChoice_time).prod g)
theorem payRate_time : ComputableInPolyTime (fun z : Current × ℕ => payRate z.1 z.2)
    (encProd currentEnc encUnary) encRat := by
  let x := id' (encIn := encProd (encProd currentEnc encUnary) rowEnc)
  have p := payChoice_time.comp (x.fst'.fst'.prod x.snd')
  have j := (optionSome encUnary).comp x.fst'.snd'
  exact rat_sum.comp (mapWithInput (fst _ _).snd'.fst'.fst' ((p.decide_eq' j).ite_decide (const (encOut := encRat) 1) (const 0)))
theorem edgeRate_time : ComputableInPolyTime (fun z : Current × ℕ => edgeRate z.1 z.2)
    (encProd currentEnc encUnary) encRat := by
  let x := id' (encIn := encProd (encProd currentEnc encUnary) rowEnc)
  have cut : ComputableInPolyTime (fun z : (Current × ℕ) × Row => cross z.1.1.1 (region z.2) z.1.2)
      (encProd (encProd currentEnc encUnary) rowEnc) encBool :=
    cross_time.comp ((x.fst'.fst'.fst'.prod x.snd'.fst'.fst').prod x.fst'.snd')
  have act := active_time.comp (x.fst'.fst'.prod x.snd')
  have term : ComputableInPolyTime (fun z : (Current × ℕ) × Row =>
      if active z.1.1 z.2 && cross z.1.1.1 (region z.2) z.1.2 then 1 else 0)
      (encProd (encProd currentEnc encUnary) rowEnc) encRat :=
    (bool_and.comp (act.prod cut)).ite (const 1) (const 0)
  exact rat_sum.comp (mapWithInput (f := fun (z : Current × ℕ) (r : Row) =>
    if active z.1 r && cross z.1.1 (region r) z.2 then 1 else 0)
    (fst currentEnc encUnary).snd'.fst'.fst' term)
theorem edgeCandidate_time : ComputableInPolyTime (fun z : Current × ℕ => edgeCandidate z.1 z.2)
    (encProd currentEnc encUnary) (encList eventEnc) := by
  let x := id' (encIn := encProd currentEnc encUnary)
  have c := listGetDWithInput x.fst'.fst'.snd'.fst' x.snd' (0:ℚ)
  have tag := (const (encOut := encBool) true).prod x.snd'
  have tight := bool_and.comp (separated_time.prod (load_time.decide_eq' c))
  have zero := (cons eventEnc).comp ((tag.prod (const 0)).prod (const []))
  have dt := rat_div' (rat_sub' c load_time) edgeRate_time
  have moving := (cons eventEnc).comp ((tag.prod dt).prod (const []))
  exact tight.ite zero ((rat_lt' (const 0) edgeRate_time).ite_decide moving (const []))
theorem vertexCandidate_time : ComputableInPolyTime (fun z : Current × ℕ => vertexCandidate z.1 z.2)
    (encProd currentEnc encUnary) (encList eventEnc) := by
  let x := id' (encIn := encProd currentEnc encUnary)
  have β := listGetDWithInput x.fst'.fst'.snd'.snd' x.snd' (0:ℚ)
  have tag := (const (encOut := encBool) false).prod x.snd'
  have dt := rat_div' (rat_sub' β spent_time) payRate_time
  have moving := (cons eventEnc).comp ((tag.prod dt).prod (const []))
  exact (rat_lt' (const 0) payRate_time).ite_decide moving (const [])
theorem candidates_time : ComputableInPolyTime candidates currentEnc (encList eventEnc) := by
  let x := fst inputEnc stateEnc
  have edges := flatMapWithInput (range.comp (m_time.comp x)) edgeCandidate_time
  have verts := flatMapWithInput (range.comp (n_time.comp x)) vertexCandidate_time
  exact (listAppend eventEnc).comp (edges.prod verts)
theorem choose_time : ComputableInPolyTime choose (encList eventEnc) (encSilentOption eventEnc) := by
  let x := id' (encIn := encProd (encProd (encList eventEnc) eventEnc) eventEnc)
  have bad := rat_lt' x.snd'.snd' x.fst'.snd'.snd'
  have a := anyWithInput (test := fun (z : List Event × Event) (b : Event) => decide (b.2 < z.2.2)) (fst _ _) bad
  exact findWithInput (test := fun (rs : List Event) (a : Event) => !(rs.any fun b => decide (b.2 < a.2)))
    (id' (encIn := encList eventEnc)) (by exact bool_not.comp a)
theorem advanceRow_time : ComputableInPolyTime (fun z : (Current × ℚ) × Row => advanceRow z.1.1 z.1.2 z.2)
    (encProd (encProd currentEnc encRat) rowEnc) rowEnc := by
  let x := id' (encIn := encProd (encProd currentEnc encRat) rowEnc)
  have t := x.fst'.snd'
  have et := rat_add' x.snd'.snd'.fst' (x.snd'.fst'.snd'.ite t (const 0))
  have g := active_time.comp (x.fst'.fst'.prod x.snd')
  have gt := rat_add' x.snd'.snd'.snd'.fst' (g.ite t (const 0))
  let y := id' (encIn := encProd (encProd (encProd currentEnc encRat) rowEnc) encUnary)
  have j := (optionSome encUnary).comp y.snd'
  have p := payChoice_time.comp (y.fst'.fst'.fst'.prod y.fst'.snd')
  have val := listGetDWithInput y.fst'.snd'.snd'.snd'.snd' y.snd' (0:ℚ)
  have ps := listTabulate (g := fun (z : (Current × ℚ) × Row) (i : ℕ) =>
    (payment z.2).getD i 0 + (if payChoice z.1.1 z.2 = some i then z.1.2 else 0)) (n_time.comp x.fst'.fst'.fst')
    (rat_add' val ((p.decide_eq' j).ite_decide y.fst'.fst'.snd' (const 0)))
  exact x.snd'.fst'.prod (et.prod (gt.prod ps))
theorem owner_time : ComputableInPolyTime (fun z : Current × ℕ => owner z.1 z.2)
    (encProd currentEnc encUnary) maskEnc := by
  let x := id' (encIn := encProd (encProd currentEnc encUnary) rowEnc)
  have hit := listGetDWithInput x.snd'.fst'.fst' x.fst'.snd' false
  have found := findWithInput (test := fun z r => live r && (region r).getD z.2 false)
    (fst _ _).snd'.fst'.fst' (bool_and.comp (x.snd'.fst'.snd'.prod hit))
  exact (optionGetDWithInput found (const (([],false),(0,(0,[]))))).fst'.fst'
theorem closeRow_time : ComputableInPolyTime (fun z : (Mask × Mask) × Row => closeRow z.1.1 z.1.2 z.2)
    (encProd maskPairEnc rowEnc) rowEnc := by
  let x := id' (encIn := encProd maskPairEnc rowEnc)
  have gone := bool_or.comp ((x.snd'.fst'.fst'.decide_eq' x.fst'.fst').prod
    (x.snd'.fst'.fst'.decide_eq' x.fst'.snd'))
  have b := bool_and.comp (x.snd'.fst'.snd'.prod (bool_not.comp gone))
  exact (x.snd'.fst'.fst'.prod b).prod x.snd'.snd'
theorem merger_time : ComputableInPolyTime (fun z : Current × ℕ => merger z.1 z.2)
    (encProd currentEnc encUnary) mergeEnc := by
  let x := id' (encIn := encProd currentEnc encUnary)
  have ends := (record_time.comp (x.fst'.fst'.fst'.fst'.fst'.prod x.snd')).fst'
  have a := owner_time.comp (x.fst'.prod ends.fst')
  have b := owner_time.comp (x.fst'.prod ends.snd')
  exact (a.prod b).prod x.snd'
theorem mergeRows_time : ComputableInPolyTime (fun z : (Input × List Row) × Merge => mergeRows z.1.1 z.1.2 z.2)
    (encProd (encProd inputEnc (encList rowEnc)) mergeEnc) (encList rowEnc) := by
  let x := id' (encIn := encProd (encProd inputEnc (encList rowEnc)) mergeEnc)
  let y := id' (encIn := encProd (encProd (encProd inputEnc (encList rowEnc)) mergeEnc) rowEnc)
  have rs := mapWithInput (f := fun (z : (Input × List Row) × Merge) (r : Row) => closeRow z.2.1.1 z.2.1.2 r) x.fst'.snd'
    (closeRow_time.comp (y.fst'.snd'.fst'.prod y.snd'))
  have new := zeroRow_time.comp (x.fst'.fst'.prod (maskOr_time.comp x.snd'.fst'))
  exact (listAppend rowEnc).comp (rs.prod ((cons rowEnc).comp (new.prod (const []))))
theorem perform_time : ComputableInPolyTime (fun z : Current × Event => perform z.1 z.2)
    (encProd currentEnc eventEnc) stateEnc := by
  let x := id' (encIn := encProd currentEnc eventEnc)
  let y := id' (encIn := encProd (encProd currentEnc eventEnc) rowEnc)
  have rs := mapWithInput (f := fun (z : Current × Event) (r : Row) => advanceRow z.1 z.2.2 r) x.fst'.snd'.fst'.fst'
    (advanceRow_time.comp ((y.fst'.fst'.prod y.fst'.snd'.snd').prod y.snd'))
  have h := merger_time.comp (x.fst'.prod x.snd'.fst'.snd')
  have new := mergeRows_time.comp ((x.fst'.fst'.prod rs).prod h)
  have log' := (listAppend mergeEnc).comp (x.fst'.snd'.fst'.snd'.prod
    ((cons mergeEnc).comp (h.prod (const []))))
  exact x.snd'.fst'.fst'.ite ((new.prod log').prod (const false))
    ((rs.prod x.fst'.snd'.fst'.snd').prod (const false))
theorem step_time : ComputableInPolyTime step currentEnc stateEnc := by
  let x := id' (encIn := currentEnc)
  have q := choose_time.comp candidates_time
  have run := optionElimWithInput (body := fun z a => perform z a) q
    (x.snd'.fst'.prod (const true)) perform_time
  apply (x.snd'.snd'.ite x.snd' run).of_enc_eq
  intro q
  cases h : choose (candidates q) <;> simp only [step,h,Function.comp_apply,Option.elim_none,Option.elim_some]
theorem cap_time : ComputableInPolyTime cap inputEnc encUnary := by
  have k := unary_succ.comp (encoding_length inputEnc)
  have f := unary_mul' (unary_mul' (unary_mul' (unary_mul' (unary_mul' (const 100) k) k) k) k) k
  have initialLength := @ComputableInPolyTime.comp Input State ℕ inputEnc stateEnc encUnary
    (fun a => (stateEnc a).length) initial (encoding_length stateEnc) initial_time
  apply (unary_add' f initialLength).of_enc_eq
  intro p
  apply congrArg encUnary
  simp only [cap, Function.comp_apply]
theorem guardedStep_time : ComputableInPolyTime (fun z : Current => guardedStep z.1 z.2)
    currentEnc stateEnc := by
  let x := id' (encIn := currentEnc)
  have t := (encoding_length stateEnc).comp step_time
  have h := unary_le' t (cap_time.comp x.fst')
  exact h.ite_decide step_time x.snd'
theorem iterations_time : ComputableInPolyTime iterations inputEnc encUnary := by
  exact unary_add' (unary_mul' (const 2) n_time) (const 1)

theorem guard_bound (p : Input) {s : State} (h : (stateEnc s).length ≤ cap p) :
    (stateEnc (guardedStep p s)).length ≤ cap p := by
  unfold guardedStep
  dsimp only
  split
  · assumption
  · exact h
theorem init_bound (p : Input) : (stateEnc (initial p)).length ≤ cap p := by
  unfold cap
  dsimp only
  omega
theorem iterate_bound (p : Input) (k : ℕ) :
    (stateEnc ((guardedStep p)^[k] (initial p))).length ≤ cap p := by
  induction k with
  | zero => exact init_bound p
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact guard_bound p ih
/-- Uniform Turing-machine polynomial time for the complete guarded
growth loop. -/
theorem full_time : ComputableInPolyTime full inputEnc stateEnc := by
  exact iterateWith (step := guardedStep) id' iterations_time initial_time guardedStep_time
    cap_time.polyBounded (fun p i _ => iterate_bound p i)

/-- The cap is an actual check, not an oracle. If the unguarded valid
trace satisfies it, the guarded and unguarded computations coincide. -/
theorem full_eq_unguarded (p : Input)
    (h : ∀ i ≤ iterations p, (stateEnc ((fun s => step (p,s))^[i] (initial p))).length ≤ cap p) :
    full p = ((fun s => step (p,s))^[iterations p] (initial p)) := by
  have eq (k : ℕ) (hk : k ≤ iterations p) :
      (guardedStep p)^[k] (initial p) = (fun s => step (p,s))^[k] (initial p) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
      have hs := h (k+1) hk
      rw [Function.iterate_succ_apply'] at hs
      change (if (stateEnc (step (p, (fun s => step (p,s))^[k] (initial p)))).length ≤ cap p then _ else _) = _
      rw [ite_eq_left hs]
  exact eq _ le_rfl

#print axioms full_time
end PCTSP.RuntimeGrowthTape
