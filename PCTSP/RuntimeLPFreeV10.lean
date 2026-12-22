module

public import PCTSP.RuntimePipelineCorrectV9
public import PCTSP.RuntimeFinalBoundV9
public import PCTSP.RuntimeStrictCompleteV9

@[expose] public section

/-! Native LP-free PCTSP pipeline, separated from the discounted-join
optimizer. Its actual two growths, scan, and decoder depend only on
lengths, prizes, root, and the prescribed first budget; no rooted LP or
threshold-supplement call is in its raw function. The first supplement
and LP optimum are used exclusively as proof comparators. -/
namespace PCTSP.RuntimeLPFree
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
abbrev Input := RuntimeInputV9.Input
abbrev inputEnc := RuntimeInputV9.inputEnc
abbrev Prepared := RuntimeDirection.Params × RuntimePreprocess.PostData
abbrev preparedEnc := encProd RuntimeDirection.paramsEnc RuntimePreprocess.postEnc
abbrev Budgeted := Input × List ℚ
abbrev budgetedEnc := encProd inputEnc ratListEnc
abbrev Optimizer := RuntimeDirection.Params → Bool × Mask
abbrev joinEnc := encProd encBool maskEnc
abbrev Output := RuntimePipeline.Output
abbrev outputEnc := RuntimePipeline.outputEnc

open RuntimePreprocess in
/-- The actual first two steps of manuscript Algorithm 1. In contrast
with `prepareWith`, neither an LP vector nor a supplement is computed. -/
def prepare (a : Budgeted) : Prepared :=
  let p := a.1
  let β := a.2
  let g := RuntimeInputV9.rawNet p
  let s1 := RuntimeGrowthTape.full (firstInput p β)
  let KB := firstPrune p s1
  let K := KB.1
  let B := KB.2
  let T := terminals g K B
  let p2 := secondInput p K
  let s2 := RuntimeGrowthTape.full p2
  let aux := (T,(forestMask g s2,(reduced p2 s2,durations s2)))
  let extra : PostData := (((g,RuntimeInputV9.root p),
    (RuntimeGrowthTape.log s2,(frozen s2,parts s2))),(K,B))
  ((aux,(g,regions s2)),extra)

/-- A proof bridge to the v9 preprocessing refinement. The arbitrary
primal tape and supplement are not evaluated by the LP-free function. -/
theorem prepare_eq (a : Budgeted) (pr : RuntimeInputV9.Primal) :
    prepare a = (let q := RuntimePreprocess.prepareWith RuntimeGrowthTape.full RuntimeSupplement.supplement (a.1,(pr,a.2)); (q.2.1.1,q.2.2)) := rfl

open RuntimePreprocess in
theorem prepare_time : ComputableInPolyTime prepare budgetedEnc preparedEnc := by
  let p := fst inputEnc ratListEnc
  let β := snd inputEnc ratListEnc
  have g := RuntimeInputV9.rawNet_time.comp p
  have s1 := RuntimeGrowthTape.full_time.comp (firstInput_time.comp (p.prod β))
  have KB := firstPrune_time.comp (p.prod s1)
  have T := terminals_time.comp (g.prod KB)
  have p2 := secondInput_time.comp (p.prod KB.fst')
  have s2 := RuntimeGrowthTape.full_time.comp p2
  have aux := T.prod ((forestMask_time.comp (g.prod s2)).prod
    (((reduced_time RuntimeGrowthTape.load_time).comp (p2.prod s2)).prod (durations_time.comp s2)))
  have q := aux.prod (g.prod (regions_time.comp s2))
  have extra := ((g.prod (RuntimeInputV9.root_time.comp p)).prod
    (s2.fst'.snd'.prod ((frozen_time.comp s2).prod (parts_time.comp s2)))).prod KB
  exact q.prod extra

/-- After an exact discounted optimizer, run the actual second backward
scan, restoration and Euler traversal from v9. -/
def finish (opt : Optimizer) (q : Prepared) : Output :=
  let j := opt q.1
  (j.1,RuntimeFinal.finish (RuntimePipeline.finalInput q.2 j.2))

theorem finish_time {opt : Optimizer}
    (ho : ComputableInPolyTime opt RuntimeDirection.paramsEnc joinEnc) :
    ComputableInPolyTime (finish opt) preparedEnc outputEnc := by
  let p := id' (encIn := preparedEnc)
  have j := ho.comp p.fst'
  exact j.fst'.prod
    (RuntimeFinal.finish_time.comp (RuntimePipeline.finalInput_time.comp (p.snd'.prod j.snd')))

def runBudgeted (opt : Optimizer) (a : Budgeted) : Output := finish opt (prepare a)

theorem runBudgeted_time {opt : Optimizer}
    (ho : ComputableInPolyTime opt RuntimeDirection.paramsEnc joinEnc) :
    ComputableInPolyTime (runBudgeted opt) budgetedEnc outputEnc :=
  (finish_time ho).comp prepare_time

/-- LP-free baseline algorithm of manuscript Algorithm 1. -/
def run (opt : Optimizer) (p : Input) : Output := runBudgeted opt (p,RuntimeInputV9.firstBudget p)

theorem run_time {opt : Optimizer}
    (ho : ComputableInPolyTime opt RuntimeDirection.paramsEnc joinEnc) :
    ComputableInPolyTime (run opt) inputEnc outputEnc :=
  (runBudgeted_time ho).comp (id'.prod RuntimeInputV9.firstBudget_time)

#print axioms prepare_time
#print axioms run_time
end PCTSP.RuntimeLPFree
