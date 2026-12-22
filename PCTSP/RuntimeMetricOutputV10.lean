module

public import PCTSP.RuntimeStrictSpecV9

@[expose] public section

/-! Native graph expansion of a metric closure route, including zero-cost
excursions to all designated vertices identified with representatives. -/
namespace PCTSP.RuntimeMetricOutput
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model
set_option maxHeartbeats 1500000

abbrev Input := RuntimeInputV9.Input
abbrev inputEnc := RuntimeInputV9.inputEnc
abbrev Arc := RuntimeEuler.Arc
abbrev Route := RuntimeEuler.Route
abbrev routeEnc := RuntimeEuler.routeEnc
abbrev pairEnc := encProd encUnary encUnary
abbrev PathInput := Input × (ℕ × ℕ)
abbrev pathInputEnc := encProd inputEnc pairEnc
abbrev PathResult := Option (ℚ × Route)
abbrev pathResultEnc := encSilentOption (encProd encRat routeEnc)
abbrev Search := PathInput → PathResult
abbrev Assignment := List (ℕ × ℕ)
abbrev assignmentEnc := encList pairEnc
abbrev Cities := List ℕ
abbrev cityEnc := encList encUnary

/-- A raw path between two labels. The default is used only on malformed
inputs or an unreachable pair; semantic refinement proves the `some` case. -/
def path (sp : Search) (p : Input) (a b : ℕ) : Route :=
  ((sp (p,(a,b))).getD (0,[])).2

theorem path_time {sp : Search} (hs : ComputableInPolyTime sp pathInputEnc pathResultEnc) :
    ComputableInPolyTime (fun z : PathInput => path sp z.1 z.2.1 z.2.2)
      pathInputEnc routeEnc := (optionGetDWithInput hs (const (0,[]))).snd'

/-- One high vertex assigned to a representative contributes a round trip
of metric distance zero. No test of a derived representative graph occurs. -/
def excursion (sp : Search) (p : Input) (a : ℕ) (b : ℕ × ℕ) : Route :=
  if b.1 = a then path sp p a b.2 ++ path sp p b.2 a else []

theorem excursion_time {sp : Search} (hs : ComputableInPolyTime sp pathInputEnc pathResultEnc) :
    ComputableInPolyTime (fun z : (Input × ℕ) × (ℕ × ℕ) => excursion sp z.1.1 z.1.2 z.2)
      (encProd (encProd inputEnc encUnary) pairEnc) routeEnc := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) pairEnc)
  have t := path_time hs
  have f := t.comp (x.fst'.fst'.prod (x.fst'.snd'.prod x.snd'.snd'))
  have b := t.comp (x.fst'.fst'.prod (x.snd'.snd'.prod x.fst'.snd'))
  exact (x.snd'.fst'.decide_eq' x.fst'.snd').ite_decide ((listAppend RuntimeEuler.arcEnc).comp (f.prod b)) (const [])

/-- Visit all high vertices assigned to the given representative, returning
there after every excursion. Distinct visits remain distinct edge labels. -/
def detours (sp : Search) (p : Input) (as : Assignment) (a : ℕ) : Route :=
  as.flatMap (excursion sp p a)

theorem detours_time {sp : Search} (hs : ComputableInPolyTime sp pathInputEnc pathResultEnc) :
    ComputableInPolyTime (fun z : (Input × Assignment) × ℕ => detours sp z.1.1 z.1.2 z.2)
      (encProd (encProd inputEnc assignmentEnc) encUnary) routeEnc := by
  let x := fst (encProd (encProd inputEnc assignmentEnc) encUnary) pairEnc
  let b := snd (encProd (encProd inputEnc assignmentEnc) encUnary) pairEnc
  exact flatMapWithInput (fst _ _).snd' ((excursion_time hs).comp ((x.fst'.fst'.prod x.snd').prod b))

/-- Each ordered leg is followed by all zero-class excursions at its arrival. -/
def leg (sp : Search) (p : Input) (as : Assignment) (ab : ℕ × ℕ) : Route :=
  path sp p ab.1 ab.2 ++ detours sp p as ab.2

theorem leg_time {sp : Search} (hs : ComputableInPolyTime sp pathInputEnc pathResultEnc) :
    ComputableInPolyTime (fun z : (Input × Assignment) × (ℕ × ℕ) => leg sp z.1.1 z.1.2 z.2)
      (encProd (encProd inputEnc assignmentEnc) pairEnc) routeEnc := by
  let x := id' (encIn := encProd (encProd inputEnc assignmentEnc) pairEnc)
  have a := (path_time hs).comp (x.fst'.fst'.prod x.snd')
  have b := (detours_time hs).comp (x.fst'.prod x.snd'.snd')
  exact (listAppend RuntimeEuler.arcEnc).comp (a.prod b)

/-- Expand a metric arrival list starting at the actual depot. A closed
metric tour ends at the depot; for a single city its arrival list is empty.
The two-dimensional scan is a `flatMap` of explicitly encoded lists. -/
def expand (sp : Search) (p : Input) (as : Assignment) (arrivals : Cities) : Route :=
  let r := RuntimeInputV9.root p
  detours sp p as r ++ (List.zip (r::arrivals) arrivals).flatMap (leg sp p as)

theorem expand_time {sp : Search} (hs : ComputableInPolyTime sp pathInputEnc pathResultEnc) :
    ComputableInPolyTime (fun z : (Input × Assignment) × Cities => expand sp z.1.1 z.1.2 z.2)
      (encProd (encProd inputEnc assignmentEnc) cityEnc) routeEnc := by
  let x := id' (encIn := encProd (encProd inputEnc assignmentEnc) cityEnc)
  have r := RuntimeInputV9.root_time.comp x.fst'.fst'
  have rs := (ComputableInPolyTime.cons encUnary).comp (r.prod x.snd')
  have legs := (zip encUnary encUnary).comp (rs.prod x.snd')
  let q := fst (encProd (encProd inputEnc assignmentEnc) cityEnc) pairEnc
  let ab := snd (encProd (encProd inputEnc assignmentEnc) cityEnc) pairEnc
  have tail := flatMapWithInput (f := fun (z : (Input × Assignment) × Cities) ab => leg sp z.1.1 z.1.2 ab) legs ((leg_time hs).comp (q.fst'.prod ab))
  have head := (detours_time hs).comp (x.fst'.prod r)
  exact (listAppend RuntimeEuler.arcEnc).comp (head.prod tail)

/-- Restore the exact incidence data from the returned labelled route. -/
def visit (p : Input) (route : Route) (j : ℕ) : Bool :=
  decide (j = RuntimeInputV9.root p) || route.any (fun a => decide (a.2 = j))

def output (p : Input) (route : Route) : RuntimePipeline.Output :=
  (true,((List.range (RuntimeInputV9.n p)).map (visit p route),
    ((List.range (RuntimeInputV9.m p)).map (RuntimeEuler.used route),route)))

theorem visit_time : ComputableInPolyTime (fun z : (Input × Route) × ℕ => visit z.1.1 z.1.2 z.2)
    (encProd (encProd inputEnc routeEnc) encUnary) encBool := by
  let x := id' (encIn := encProd (encProd inputEnc routeEnc) encUnary)
  let q := fst (encProd (encProd inputEnc routeEnc) encUnary) RuntimeEuler.arcEnc
  let a := snd (encProd (encProd inputEnc routeEnc) encUnary) RuntimeEuler.arcEnc
  have test := anyWithInput (test := fun (z : (Input × Route) × ℕ) (a : Arc) => decide (a.2 = z.2)) (fst _ _).snd' (a.snd'.decide_eq' q.snd')
  exact bool_or.comp ((x.snd'.decide_eq' (RuntimeInputV9.root_time.comp x.fst'.fst')).prod test)

theorem output_time : ComputableInPolyTime (fun z : Input × Route => output z.1 z.2)
    (encProd inputEnc routeEnc) RuntimePipeline.outputEnc := by
  let p := fst inputEnc routeEnc
  let w := snd inputEnc routeEnc
  have m := RuntimeInputV9.m_time.comp p
  have n := RuntimeInputV9.n_time.comp p
  have v := listTabulate (g := fun z j => visit z.1 z.2 j) n visit_time
  let zi := fst (encProd inputEnc routeEnc) encUnary
  let j := snd (encProd inputEnc routeEnc) encUnary
  have c := listTabulate (g := fun (z : Input × Route) j => RuntimeEuler.used z.2 j) m (RuntimeEuler.used_time.comp (zi.snd'.prod j))
  exact (const true).prod (v.prod (c.prod w))

def lift (sp : Search) (p : Input) (as : Assignment) (arrivals : Cities) : RuntimePipeline.Output :=
  output p (expand sp p as arrivals)

theorem lift_time {sp : Search} (hs : ComputableInPolyTime sp pathInputEnc pathResultEnc) :
    ComputableInPolyTime (fun z : (Input × Assignment) × Cities => lift sp z.1.1 z.1.2 z.2)
      (encProd (encProd inputEnc assignmentEnc) cityEnc) RuntimePipeline.outputEnc :=
  output_time.comp ((fst (encProd inputEnc assignmentEnc) cityEnc).fst'.prod (expand_time hs))

#print axioms lift_time

end PCTSP.RuntimeMetricOutput
