module

public import PCTSP.RuntimeDirectionLoopV9
public import PCTSP.EpigraphV6
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

@[expose] public section

/-! Native strong separation for the discounted-join epigraph LP with an
objective threshold. The odd-cut check is the actual certified integer
capacity separator. The remaining rows are explicit. No claim about an
oracle-to-optimization algorithm is made in this module. -/
namespace PCTSP.RuntimeDiscountedSeparator
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
set_option maxHeartbeats 1000000

abbrev Params := RuntimeDirection.Params
abbrev paramsEnc := RuntimeDirection.paramsEnc
abbrev Primal := List ℚ × List ℚ
abbrev primalEnc := ratPairEnc
abbrev Input := Params × (Primal × ℚ)
abbrev inputEnc := encProd paramsEnc (encProd primalEnc encRat)
/-- Left: exact box/odd-cut witness. Right: pairs (kind,index), with kinds
1,2,3 for lower bound, upper bound, and epigraph inequality of a region;
4 is the objective upper bound. -/
abbrev Row := RuntimeOddCut.Row ⊕ (ℕ × ℕ)
abbrev rowEnc := encSum RuntimeOddCut.rowEnc (encProd encUnary encUnary)

def graph (p : Input) : Net := p.1.2.1
def terminalMask (p : Input) : Mask := p.1.1.1
def lengths (p : Input) : List ℚ := p.1.1.2.2.1
def tolls (p : Input) : List ℚ := p.1.1.2.2.2
def regions (p : Input) : List Mask := p.1.2.2
def edgePoint (p : Input) : List ℚ := p.2.1.1
def slackPoint (p : Input) : List ℚ := p.2.1.2
def threshold (p : Input) : ℚ := p.2.2

def objective (p : Input) : ℚ := ratDot (lengths p) (edgePoint p) + ratDot (tolls p) (slackPoint p)
def cutAt (p : Input) (i : ℕ) : ℚ := cutMass (graph p) ((regions p).getD i []) (edgePoint p)

def oddInput (p : Input) : RuntimeOddCut.Input :=
  ((graph p,terminalMask p),(WTAP.Frontier.scale (edgePoint p),RuntimeActiveData.clearCosts (edgePoint p)))
def checkOdd (p : Input) : Option RuntimeOddCut.Row := RuntimeOddCut.separate (oddInput p)

def regionKind (p : Input) (i : ℕ) : ℕ :=
  let s := (slackPoint p).getD i 0
  if s < 0 then 1 else if (graph p).2.length < s then 2 else if s < cutAt p i - 2 then 3 else 0

def findRegion (p : Input) : Option ℕ := (List.range (regions p).length).find? fun i => regionKind p i != 0

def checkExplicit (p : Input) : Option Row :=
  if let some i := findRegion p then some (.inr (regionKind p i,i))
  else if threshold p < objective p then some (.inr (4,0)) else none

def separate (p : Input) : Option Row :=
  if let some r := checkOdd p then some (.inl r) else checkExplicit p

section Time

theorem graph_time : ComputableInPolyTime graph inputEnc netEnc := (fst _ _).snd'.fst'
theorem terminalMask_time : ComputableInPolyTime terminalMask inputEnc maskEnc := (fst _ _).fst'.fst'
theorem lengths_time : ComputableInPolyTime lengths inputEnc ratListEnc := (fst _ _).fst'.snd'.snd'.fst'
theorem tolls_time : ComputableInPolyTime tolls inputEnc ratListEnc := (fst _ _).fst'.snd'.snd'.snd'
theorem regions_time : ComputableInPolyTime regions inputEnc (encList maskEnc) := (fst _ _).snd'.snd'
theorem edgePoint_time : ComputableInPolyTime edgePoint inputEnc ratListEnc := (snd _ _).fst'.fst'
theorem slackPoint_time : ComputableInPolyTime slackPoint inputEnc ratListEnc := (snd _ _).fst'.snd'
theorem threshold_time : ComputableInPolyTime threshold inputEnc encRat := (snd _ _).snd'

theorem objective_time : ComputableInPolyTime objective inputEnc encRat :=
  rat_add' (ratDot_time.comp (lengths_time.prod edgePoint_time)) (ratDot_time.comp (tolls_time.prod slackPoint_time))

theorem oddInput_time : ComputableInPolyTime oddInput inputEnc RuntimeOddCut.inputEnc :=
  (graph_time.prod terminalMask_time).prod (((intBin_natCast.comp RuntimeJoinInput.scale_time).prod
    RuntimeActiveData.clearCosts_time).comp edgePoint_time)

theorem checkOdd_time : ComputableInPolyTime checkOdd inputEnc (encSilentOption RuntimeOddCut.rowEnc) :=
  RuntimeOddCut.separate_time.comp oddInput_time

theorem cutAt_time : ComputableInPolyTime (fun p : Input × ℕ => cutAt p.1 p.2)
    (encProd inputEnc encUnary) encRat := by
  let p := fst inputEnc encUnary
  let i := snd inputEnc encUnary
  exact cutMass_time.comp (((graph_time.comp p).prod (listGetDWithInput (regions_time.comp p) i [])).prod
    (edgePoint_time.comp p))

theorem regionKind_time : ComputableInPolyTime (fun p : Input × ℕ => regionKind p.1 p.2)
    (encProd inputEnc encUnary) encUnary := by
  let p := fst inputEnc encUnary
  let i := snd inputEnc encUnary
  let s := listGetDWithInput (slackPoint_time.comp p) i (0:ℚ)
  let m := (rat_natCast.comp unary_to_binary).comp ((length_list edgeEnc).comp (graph_time.comp p).snd')
  exact (rat_lt' s (const 0)).ite (const 1) ((rat_lt' m s).ite (const 2)
    ((rat_lt' s (rat_sub' cutAt_time (const 2))).ite (const 3) (const 0)))

theorem findRegion_time : ComputableInPolyTime findRegion inputEnc (encSilentOption encUnary) := by
  have t := range.comp ((length_list maskEnc).comp regions_time)
  exact findWithInput t (bool_not.comp (regionKind_time.decide_eq' (const 0)))

theorem checkExplicit_time : ComputableInPolyTime checkExplicit inputEnc (encSilentOption rowEnc) := by
  let r := optionGetDWithInput findRegion_time (const 0)
  let mk := (optionSome rowEnc).comp (sumInr RuntimeOddCut.rowEnc (encProd encUnary encUnary))
  let good := mk.comp ((regionKind_time.comp (id'.prod r)).prod r)
  refine ((optionIsSome findRegion_time).ite good ((rat_lt' threshold_time objective_time).ite
    (const (some (.inr (4,0)))) (const none))).of_enc_eq ?_
  intro x
  cases e : findRegion x <;> simp [checkExplicit,Function.comp_apply,e]

theorem separate_time : ComputableInPolyTime separate inputEnc (encSilentOption rowEnc) := by
  let r := optionGetDWithInput checkOdd_time (const ((false,false),0,[]))
  let mk := (optionSome rowEnc).comp (sumInl RuntimeOddCut.rowEnc (encProd encUnary encUnary))
  refine ((optionIsSome checkOdd_time).ite (mk.comp r) checkExplicit_time).of_enc_eq ?_
  intro x
  cases e : checkOdd x <;> simp [separate,Function.comp_apply,e]

end Time

#print axioms separate_time
end PCTSP.RuntimeDiscountedSeparator
