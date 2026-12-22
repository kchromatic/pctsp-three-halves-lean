module

public import PCTSP.RoutingIterateV13

@[expose] public section

/-! Uniformity under a varying list of remaining coordinates. The list
is passed unchanged to every invocation of the inner solver. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

abbrev Param := List ℕ
abbrev ParamAlgo := Param → MultiSolver
abbrev ptInput := encProd citiesEnc encQ
abbrev ParamTimed (f : ParamAlgo) :=
  ComputableInPolyTime (fun z : Param × Q => f z.1 z.2) ptInput encB
variable {f : ParamAlgo}

theorem runPlan_param (w : ℕ) (hf : ParamTimed f) : ComputableInPolyTime
    (fun z : (Param × Context) × PatternCode =>
      runPlan w (f z.1.1) z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2)
    (encProd (encProd citiesEnc ctxEnc) codeEnc) encB := by
  let z := id' (encIn := encProd (encProd citiesEnc ctxEnc) codeEnc)
  let t := z.fst'.snd'
  let q := t.fst'
  let r := t.snd'.snd'.fst'
  let a := t.snd'.snd'.snd'
  let c := z.snd'
  let m := meet_time.comp (q.prod (r.fst'.prod a))
  let l := fetch_time.comp (t.snd'.fst'.prod (m.prod c.fst'))
  let u := masked_time.comp (q.prod r)
  let v := minus_time.comp (q.prod a)
  let b := hf.comp (z.fst'.fst'.prod (masked_time.comp (u.prod (v.prod c.snd'.fst'))))
  exact (execute_time w).comp (c.snd'.snd'.prod (l.prod b))

abbrev rowParam := encProd citiesEnc rowInputEnc

theorem eval_param (w : ℕ) (hf : ParamTimed f) : ComputableInPolyTime
    (fun z : Param × RowInput => evaluate w (f z.1) z.2.1.1.1 z.2.1.1.2 z.2.1.2 z.2.2)
    rowParam encB := by
  let z := id' (encIn := rowParam)
  let t := z.snd'
  let a := t.fst'.fst'
  let u := masked_time.comp (a.fst'.prod t.snd')
  let g := (generate_time w).comp ((vertices_time.comp a.fst').prod t.snd'.snd')
  let x := id' (encIn := encProd rowParam citiesEnc)
  let y := x.fst'.snd'
  let p := x.fst'.fst'.prod (y.fst'.fst'.fst'.prod (y.fst'.snd'.prod (y.snd'.prod x.snd')))
  let t := over (g.comp x.fst') ((runPlan_param w hf).comp
    ((p.comp (fst _ _)).prod (snd _ _)))
  exact select_time.comp ((u.prod (hf.comp (z.fst'.prod u))).prod (many (prefix_time.comp a) t))

abbrev paramArgs := encProd citiesEnc argsEnc
theorem init_param (w : ℕ) (hf : ParamTimed f) :
    ComputableInPolyTime (fun z : Param × Args => initTable w (f z.1) z.2)
      paramArgs tabEnc := by
  let z := id' (encIn := encProd paramArgs keyEnc)
  let u := masked_time.comp (z.fst'.snd'.fst'.prod z.snd')
  exact over ((indices_time w).comp (snd _ _))
    (z.snd'.prod (writeRow_time.comp (hf.comp (z.fst'.fst'.prod u))))

theorem advance_param (w : ℕ) (hf : ParamTimed f) :
    ComputableInPolyTime (fun z : (Param × Args) × Tab => advance w (f z.1.1) z.1.2 z.2)
      (encProd paramArgs tabEnc) tabEnc := by
  let z := id' (encIn := encProd (encProd paramArgs tabEnc) keyEnc)
  let a := z.fst'.fst'
  let e := (eval_param w hf).comp (a.fst'.prod ((a.snd'.prod z.fst'.snd').prod z.snd'))
  exact over ((indices_time w).comp (fst _ _).snd') (z.snd'.prod (writeRow_time.comp e))

theorem build_param (w : ℕ) (hf : ParamTimed f) :
    ComputableInPolyTime (fun z : Param × Args => build w (f z.1) z.2)
      paramArgs tabEnc := by
  let x := id' (encIn := paramArgs)
  refine iterateWith (step := fun z : Param × Args => advanceTable w (f z.1) z.2)
    (init := fun z : Param × Args => seedTable w (f z.1) z.2) x x.snd'.fst'.fst'
    ((check_time w).comp (x.snd'.prod (init_param w hf)))
    ((check_time w).comp ((fst _ _).snd'.prod (advance_param w hf)))
    ((budget_time w).comp x.snd').polyBounded ?_
  intro p i _
  cases i with
  | zero => exact check_bound _ _ _
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact check_bound _ _ _

theorem pass_param (w : ℕ) (hf : ParamTimed f) :
    ComputableInPolyTime (fun z : Param × Args => runPass w (f z.1) z.2)
      paramArgs encB := by
  let x := (id' (encIn := paramArgs)).snd'
  exact fetch_time.comp ((build_param w hf).prod ((vertices_time.comp x.fst').prod
    x.fst'.snd'.snd'.snd'))

end PCTSP.RoutingReduction.Tape
