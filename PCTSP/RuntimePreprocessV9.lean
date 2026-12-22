module

public import PCTSP.RuntimeArithmeticV9
public import PCTSP.RuntimeGrowthTapeDefsV9
public import PCTSP.RuntimeScanV9
public import PCTSP.RuntimeDirectionV9
public import PCTSP.RuntimeSupplementV9Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

/-! Native preprocessing on the common graph format. Both growth passes
produce sparse chronological rows; the first pass supplies a rooted pruned
tree and its odd vertices, the second pass supplies the interpolation
regions and reduced costs. The postprocessing data retain both pruning
and merger histories. -/
namespace PCTSP.RuntimePreprocess
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
abbrev Input := RuntimeInputV9.Input
abbrev inputEnc := RuntimeInputV9.inputEnc
abbrev GrowthInput := RuntimeGrowthTape.Input
abbrev GrowthState := RuntimeGrowthTape.State
abbrev Row := RuntimeGrowthTape.Row
abbrev rowEnc := RuntimeGrowthTape.rowEnc
abbrev growthEnc := RuntimeGrowthTape.inputEnc
abbrev stateEnc := RuntimeGrowthTape.stateEnc
abbrev mergeEnc := RuntimeGrowthTape.mergeEnc
abbrev Merge := RuntimeGrowthTape.Merge
abbrev SuppInput := RuntimeScan.Params × ((Mask × Mask × Mask) × List ℚ)
abbrev suppEnc := encProd RuntimeScan.paramsEnc (encProd (encProd maskEnc (encProd maskEnc maskEnc)) ratListEnc)
abbrev PostData := ((Net × ℕ) × (List Merge × (List Mask × List Mask))) × (Mask × Mask)
abbrev postEnc := encProd (encProd (encProd netEnc encUnary)
  (encProd (encList mergeEnc) (encProd (encList maskEnc) (encList maskEnc)))) maskPairEnc
abbrev Output := Bool × (RuntimeDirection.Input × PostData)
abbrev outputEnc := encProd encBool (encProd RuntimeDirection.inputEnc postEnc)

def activeRows (s : GrowthState) : List Row :=
  (RuntimeGrowthTape.rows s).filter fun r => decide (0 < RuntimeGrowthTape.grow r)
def frozen (s : GrowthState) : List Mask :=
  ((RuntimeGrowthTape.rows s).filter fun r =>
    decide (RuntimeGrowthTape.grow r < RuntimeGrowthTape.elapsed r)).map RuntimeGrowthTape.region
def parts (s : GrowthState) : List Mask :=
  ((RuntimeGrowthTape.rows s).filter RuntimeGrowthTape.live).map RuntimeGrowthTape.region
def regions (s : GrowthState) : List Mask := (activeRows s).map RuntimeGrowthTape.region
def durations (s : GrowthState) : List ℚ := (activeRows s).map RuntimeGrowthTape.grow

private theorem rows_time : ComputableInPolyTime RuntimeGrowthTape.rows stateEnc (encList rowEnc) :=
  (fst _ _).fst'
private theorem log_time : ComputableInPolyTime RuntimeGrowthTape.log stateEnc (encList mergeEnc) :=
  (fst _ _).snd'
private theorem region_time : ComputableInPolyTime RuntimeGrowthTape.region rowEnc maskEnc :=
  (fst _ _).fst'
private theorem grow_time : ComputableInPolyTime RuntimeGrowthTape.grow rowEnc encRat :=
  (snd _ _).snd'.fst'
theorem activeRows_time : ComputableInPolyTime activeRows stateEnc (encList rowEnc) :=
  (filter (rat_lt' (const 0) grow_time)).comp rows_time
theorem frozen_time : ComputableInPolyTime frozen stateEnc (encList maskEnc) :=
  (map region_time).comp ((filter (rat_lt' grow_time (snd _ _).fst')).comp rows_time)
theorem parts_time : ComputableInPolyTime parts stateEnc (encList maskEnc) :=
  (map region_time).comp ((filter (fst _ _).snd').comp rows_time)
theorem regions_time : ComputableInPolyTime regions stateEnc (encList maskEnc) :=
  (map region_time).comp activeRows_time
theorem durations_time : ComputableInPolyTime durations stateEnc ratListEnc :=
  (map grow_time).comp activeRows_time

/-- Selected labelled edges from a chronological merger log. -/
def forestMask (g : Net) (s : GrowthState) : Mask :=
  (List.range g.2.length).map fun i => (RuntimeGrowthTape.log s).any fun e => decide (e.2 = i)
theorem forestMask_time :
    ComputableInPolyTime (fun z : Net × GrowthState => forestMask z.1 z.2)
      (encProd netEnc stateEnc) maskEnc := by
  let p := fst (encProd netEnc stateEnc) encUnary
  let zEnc := encProd (encProd netEnc stateEnc) encUnary
  have check := anyWithInput (test := fun (p : (Net × GrowthState) × ℕ) (e : Merge) => decide (e.2 = p.2)) (log_time.comp p.snd')
    ((snd zEnc mergeEnc).snd'.decide_eq' (fst zEnc mergeEnc).snd')
  exact listTabulate (length_list' (fst netEnc stateEnc).snd') check

def terminals (g : Net) (K B : Mask) : Mask :=
  (List.range g.1).map fun i => K.getD i false &&
    decide (maskCount (maskAnd B (cutMask g (singletonMask g.1 i))) % 2 = 1)
abbrev termEnc := encProd netEnc maskPairEnc
theorem terminals_time :
    ComputableInPolyTime (fun z : Net × Mask × Mask => terminals z.1 z.2.1 z.2.2)
      termEnc maskEnc := by
  let p := fst termEnc encUnary
  let i := snd termEnc encUnary
  have one := singletonMask_time.comp (p.fst'.fst'.prod i)
  have cut := cutMask_time.comp (p.fst'.prod one)
  have deg := maskCount_time.comp (maskAnd_time.comp (p.snd'.snd'.prod cut))
  exact listTabulate (fst _ _).fst'
    (bool_and.comp ((listGetDWithInput p.snd'.fst' i false).prod
      ((unary_mod' deg (const 2)).decide_eq' (const 1))))

def firstInput (p : Input) (β : List ℚ) : GrowthInput :=
  (((RuntimeInputV9.rawNet p,RuntimeInputV9.rootMask p),true),(RuntimeInputV9.costs p,β))
theorem firstInput_time :
    ComputableInPolyTime (fun z : Input × List ℚ => firstInput z.1 z.2)
      (encProd inputEnc ratListEnc) growthEnc := by
  let p := fst inputEnc ratListEnc
  exact (((RuntimeInputV9.rawNet_time.comp p).prod (RuntimeInputV9.rootMask_time.comp p)).prod
    (const true)).prod ((RuntimeInputV9.costs_time.comp p).prod (snd _ _))

def firstPrune (p : Input) (s : GrowthState) : Mask × Mask :=
  RuntimeRootPrune.prune (((RuntimeInputV9.rawNet p,RuntimeInputV9.rootMask p),frozen s),
    (fullMask (RuntimeInputV9.n p),forestMask (RuntimeInputV9.rawNet p) s))
theorem firstPrune_time :
    ComputableInPolyTime (fun z : Input × GrowthState => firstPrune z.1 z.2)
      (encProd inputEnc stateEnc) maskPairEnc := by
  let p := fst inputEnc stateEnc
  let s := snd inputEnc stateEnc
  have net := RuntimeInputV9.rawNet_time.comp p
  exact RuntimeRootPrune.prune_time.comp (((net.prod (RuntimeInputV9.rootMask_time.comp p)).prod
    (frozen_time.comp s)).prod ((fullMask_time.comp (RuntimeInputV9.n_time.comp p)).prod
      (forestMask_time.comp (net.prod s))))

def secondInput (p : Input) (K : Mask) : GrowthInput :=
  (((RuntimeInputV9.rawNet p,K),false),(RuntimeInputV9.costs p,RuntimeInputV9.secondBudget p))
theorem secondInput_time :
    ComputableInPolyTime (fun z : Input × Mask => secondInput z.1 z.2)
      (encProd inputEnc maskEnc) growthEnc := by
  let p := fst inputEnc maskEnc
  exact (((RuntimeInputV9.rawNet_time.comp p).prod (snd _ _)).prod (const false)).prod
    ((RuntimeInputV9.costs_time.comp p).prod (RuntimeInputV9.secondBudget_time.comp p))

def reduced (p : GrowthInput) (s : GrowthState) : List ℚ :=
  (List.range (RuntimeGrowthTape.m p)).map
    fun i => p.2.1.getD i 0 - RuntimeGrowthTape.load (p,s) i
theorem reduced_time
    (hload : ComputableInPolyTime (fun z : RuntimeGrowthTape.Current × ℕ =>
      RuntimeGrowthTape.load z.1 z.2)
      (encProd RuntimeGrowthTape.currentEnc encUnary) encRat) :
    ComputableInPolyTime (fun z : GrowthInput × GrowthState => reduced z.1 z.2)
      RuntimeGrowthTape.currentEnc ratListEnc := by
  let p := fst RuntimeGrowthTape.currentEnc encUnary
  let i := snd RuntimeGrowthTape.currentEnc encUnary
  exact listTabulate (length_list' (fst growthEnc stateEnc).fst'.fst'.fst'.snd')
    (rat_sub' (listGetDWithInput p.fst'.snd'.fst' i 0) hload)

abbrev PreparedInput := Input × (RuntimeInputV9.Primal × List ℚ)
abbrev preparedEnc := encProd inputEnc (encProd RuntimeInputV9.primalEnc ratListEnc)

def prepareWith (runGrowth : GrowthInput → GrowthState) (supp : SuppInput → List ℚ)
    (a : PreparedInput) : Output :=
  let p := a.1
  let xy := a.2.1
  let β := a.2.2
  let g := RuntimeInputV9.rawNet p
  let s1 := runGrowth (firstInput p β)
  let KB := firstPrune p s1
  let K := KB.1
  let B := KB.2
  let T := terminals g K B
  let u := supp ((g,RuntimeGrowthTape.log s1),((K,B,T),xy.2.2))
  let p2 := secondInput p K
  let s2 := runGrowth p2
  let z := RuntimeInputV9.supplemented xy.2.1 u
  let aux := (T,(forestMask g s2,(reduced p2 s2,durations s2)))
  let q : RuntimeDirection.Input := ((aux,(g,regions s2)),z)
  let extra : PostData := (((g,RuntimeInputV9.root p),(RuntimeGrowthTape.log s2,(frozen s2,parts s2))),(K,B))
  (xy.1,(q,extra))

theorem prepareWith_time {runGrowth : GrowthInput → GrowthState} {supp : SuppInput → List ℚ}
    (hg : ComputableInPolyTime runGrowth growthEnc stateEnc)
    (hs : ComputableInPolyTime supp suppEnc ratListEnc)
    (hl : ComputableInPolyTime (fun z : RuntimeGrowthTape.Current × ℕ =>
      RuntimeGrowthTape.load z.1 z.2)
      (encProd RuntimeGrowthTape.currentEnc encUnary) encRat) :
    ComputableInPolyTime (prepareWith runGrowth supp) preparedEnc outputEnc := by
  let p := fst inputEnc (encProd RuntimeInputV9.primalEnc ratListEnc)
  let xy := (snd inputEnc (encProd RuntimeInputV9.primalEnc ratListEnc)).fst'
  let β := (snd inputEnc (encProd RuntimeInputV9.primalEnc ratListEnc)).snd'
  have g := RuntimeInputV9.rawNet_time.comp p
  have s1 := hg.comp (firstInput_time.comp (p.prod β))
  have KB := firstPrune_time.comp (p.prod s1)
  have T := terminals_time.comp (g.prod KB)
  have u := hs.comp ((g.prod (log_time.comp s1)).prod
    ((KB.fst'.prod (KB.snd'.prod T)).prod xy.snd'.snd'))
  have p2 := secondInput_time.comp (p.prod KB.fst')
  have s2 := hg.comp p2
  have z := RuntimeInputV9.supplemented_time.comp (xy.snd'.fst'.prod u)
  have aux := T.prod ((forestMask_time.comp (g.prod s2)).prod
    (((reduced_time hl).comp (p2.prod s2)).prod (durations_time.comp s2)))
  have q := (aux.prod (g.prod (regions_time.comp s2))).prod z
  have extra := ((g.prod (RuntimeInputV9.root_time.comp p)).prod
    ((log_time.comp s2).prod ((frozen_time.comp s2).prod (parts_time.comp s2)))).prod KB
  exact xy.fst'.prod (q.prod extra)

def baselineInput (p : Input) : PreparedInput :=
  (p,(RuntimeInputV9.solveLP p,RuntimeInputV9.firstBudget p))

theorem baselineInput_time : ComputableInPolyTime baselineInput inputEnc preparedEnc :=
  id'.prod (RuntimeInputV9.solveLP_time.prod RuntimeInputV9.firstBudget_time)

def preprocessWith (runGrowth : GrowthInput → GrowthState) (supp : SuppInput → List ℚ)
    (p : Input) : Output := prepareWith runGrowth supp (baselineInput p)

theorem preprocessWith_time {runGrowth : GrowthInput → GrowthState} {supp : SuppInput → List ℚ}
    (hg : ComputableInPolyTime runGrowth growthEnc stateEnc)
    (hs : ComputableInPolyTime supp suppEnc ratListEnc)
    (hl : ComputableInPolyTime (fun z : RuntimeGrowthTape.Current × ℕ =>
      RuntimeGrowthTape.load z.1 z.2)
      (encProd RuntimeGrowthTape.currentEnc encUnary) encRat) :
    ComputableInPolyTime (preprocessWith runGrowth supp) inputEnc outputEnc :=
  (prepareWith_time hg hs hl).comp baselineInput_time

def preprocess : Input → Output := preprocessWith RuntimeGrowthTape.full RuntimeSupplement.supplement
#print axioms preprocessWith_time
#print axioms firstPrune_time
#print axioms terminals_time
end PCTSP.RuntimePreprocess
