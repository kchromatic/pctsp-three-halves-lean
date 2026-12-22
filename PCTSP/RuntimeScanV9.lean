module

public import PCTSP.RuntimeGraphOpsV9

@[expose] public section

/-! Native rooted pruning and reverse merger replay, on labelled masks.
Both operations preserve fixed-width finite state and use polynomially many
iterations. No oracle for arbitrary cuts or large subsets is needed. -/
set_option maxHeartbeats 1500000
namespace PCTSP.RuntimeRootPrune
open WTAP.Frontier.Flow WTAP.Frontier.ParityCut Turing.MultiTapeTM ComputableInPolyTime RuntimeGraphOps
abbrev Params := (Net × Mask) × List Mask
abbrev paramsEnc := encProd (encProd netEnc maskEnc) (encList maskEnc)
abbrev State := Mask × Mask
abbrev stateEnc := encProd maskEnc maskEnc
abbrev Input := Params × State
abbrev inputEnc := encProd paramsEnc stateEnc

def bad (p : Input) (s : Mask) : Bool :=
  maskDisjoint s p.1.1.2 && ! maskDisjoint s p.2.1 &&
    decide (maskCount (maskAnd p.2.2 (cutMask p.1.1.1 s)) ≤ 1)

def findBad (p : Input) : Option Mask := p.1.2.find? (bad p)

def remove (p : Input) (s : Mask) : State :=
  (maskDiff p.2.1 s,maskAnd p.2.2 (outsideMask p.1.1.1 s))

def step (p : Params) (s : State) : State :=
  match findBad (p,s) with
  | none => s
  | some t => remove (p,s) t

def prune (p : Input) : State := (step p.1)^[p.1.1.1.1] p.2

theorem bad_time : ComputableInPolyTime (fun z : Input × Mask => bad z.1 z.2)
    (encProd inputEnc maskEnc) encBool := by
  let p := fst inputEnc maskEnc
  let s := snd inputEnc maskEnc
  have d := maskDisjoint_time.comp (s.prod p.fst'.fst'.snd')
  have i := bool_not.comp (maskDisjoint_time.comp (s.prod p.snd'.fst'))
  have cut := cutMask_time.comp (p.fst'.fst'.fst'.prod s)
  have n := maskCount_time.comp (maskAnd_time.comp (p.snd'.snd'.prod cut))
  exact bool_and.comp ((bool_and.comp (d.prod i)).prod (unary_le.comp (n.prod (const 1))))

theorem findBad_time : ComputableInPolyTime findBad inputEnc (encSilentOption maskEnc) :=
  findWithInput (test := bad) ((fst paramsEnc stateEnc).snd') bad_time

theorem remove_time : ComputableInPolyTime (fun z : Input × Mask => remove z.1 z.2)
    (encProd inputEnc maskEnc) stateEnc := by
  let p := fst inputEnc maskEnc
  let s := snd inputEnc maskEnc
  exact (maskDiff_time.comp (p.snd'.fst'.prod s)).prod
    (maskAnd_time.comp (p.snd'.snd'.prod (outsideMask_time.comp (p.fst'.fst'.fst'.prod s))))

theorem step_time : ComputableInPolyTime (fun z : Input => step z.1 z.2) inputEnc stateEnc := by
  have f := findBad_time
  have get := optionGetDWithInput f (const [])
  have upd := remove_time.comp (id'.prod get)
  apply ((optionIsSome f).ite upd (snd _ _)).of_enc_eq
  intro z; cases h : findBad z <;> simp [step,Function.comp_apply,h]

theorem step_length (p : Params) (s : State) :
    (step p s).1.length = s.1.length ∧ (step p s).2.length = s.2.length := by
  unfold step; split <;> simp [remove]

theorem step_size (p : Params) (s : State) :
    (stateEnc (step p s)).length = (stateEnc s).length := by
  obtain ⟨hl,hr⟩ := step_length p s
  simp [stateEnc,RuntimePrune.mask_length_enc,hl,hr]

theorem prune_time : ComputableInPolyTime prune inputEnc stateEnc := by
  let p := fst paramsEnc stateEnc
  exact iterateWith_of_bounded_growth (step := step) p p.fst'.fst'.fst' (snd _ _)
    step_time (const 0 (encIn := inputEnc)).polyBounded
    (by intro z s; rw [step_size, Nat.add_zero])

#print axioms prune_time
end PCTSP.RuntimeRootPrune

namespace PCTSP.RuntimeScan
open WTAP.Frontier.Flow WTAP.Frontier.ParityCut Turing.MultiTapeTM ComputableInPolyTime RuntimeGraphOps

/-- The child masks of a merger are ordered by endpoints of its joining edge. -/
abbrev Merge := (Mask × Mask) × ℕ
abbrev mergeEnc := encProd (encProd maskEnc maskEnc) encUnary
abbrev Params := Net × List Merge
abbrev paramsEnc := encProd netEnc (encList mergeEnc)
abbrev State := Mask × (Mask × Mask)
abbrev stateEnc := encProd maskEnc (encProd maskEnc maskEnc)
abbrev Input := Params × Mask
abbrev inputEnc := encProd paramsEnc maskEnc

/-- Temporarily mark the endpoint in the rootless child. Keep the edge,
and orient its head towards that child. On two marked children, omit
this edge; on two unmarked children, omit the entire unmarked subtree. -/
def visit (g : Net) (s : State) (x : Merge) : State :=
  let a := maskDisjoint x.1.1 s.1
  let b := maskDisjoint x.1.2 s.1
  if a = b then s else
  let endpts := (record g x.2).1
  (maskInsert s.1 (if a then endpts.1 else endpts.2),
    maskInsert s.2.1 x.2,maskSet s.2.2 x.2 a)

def init (p : Input) : State := (p.2,emptyMask p.1.1.2.length,emptyMask p.1.1.2.length)

def replay (p : Input) : State := p.1.2.foldr (fun x s => visit p.1.1 s x) (init p)

def visitIndex (p : Params) (s : State) (i : ℕ) : State :=
  let j := p.2.length - (i+1)
  visit p.1 s (p.2.getD j (([],[]),0))

def scan (p : Input) : State := (List.range p.1.2.length).foldl (visitIndex p.1) (init p)

theorem visit_time : ComputableInPolyTime (fun z : (Net × State) × Merge => visit z.1.1 z.1.2 z.2)
    (encProd (encProd netEnc stateEnc) mergeEnc) stateEnc := by
  let p := fst (encProd netEnc stateEnc) mergeEnc
  let x := snd (encProd netEnc stateEnc) mergeEnc
  let s := p.snd'
  have a := maskDisjoint_time.comp (x.fst'.fst'.prod s.fst')
  have b := maskDisjoint_time.comp (x.fst'.snd'.prod s.fst')
  have ends := (record_time.comp (p.fst'.prod x.snd')).fst'
  have root := a.ite ends.fst' ends.snd'
  have newR := maskInsert_time.comp (s.fst'.prod root)
  have edge := maskInsert_time.comp (s.snd'.fst'.prod x.snd')
  have head := maskSet_time.comp ((s.snd'.snd'.prod x.snd').prod a)
  exact ((a.decide_eq' b).ite s (newR.prod (edge.prod head))).of_enc_eq fun _ => by simp [visit]

theorem init_time : ComputableInPolyTime init inputEnc stateEnc := by
  let p := fst paramsEnc maskEnc
  have q := emptyMask_time.comp ((length_list edgeEnc).comp p.fst'.snd')
  exact (snd _ _).prod (q.prod q)

theorem visitIndex_time : ComputableInPolyTime (fun z : (Params × State) × ℕ => visitIndex z.1.1 z.1.2 z.2)
    (encProd (encProd paramsEnc stateEnc) encUnary) stateEnc := by
  let p := fst (encProd paramsEnc stateEnc) encUnary
  let i := snd (encProd paramsEnc stateEnc) encUnary
  have j := unary_sub' ((length_list mergeEnc).comp p.fst'.snd') (unary_add' i (const 1))
  have x := listGetDWithInput p.fst'.snd' j (([],[]),0)
  exact visit_time.comp ((p.fst'.fst'.prod p.snd').prod x)

theorem visit_length (g : Net) (s : State) (x : Merge) :
    (visit g s x).1.length = s.1.length ∧
      (visit g s x).2.1.length = s.2.1.length ∧
      (visit g s x).2.2.length = s.2.2.length := by
  unfold visit; dsimp only; split <;> simp

theorem visit_size (g : Net) (s : State) (x : Merge) :
    (stateEnc (visit g s x)).length = (stateEnc s).length := by
  obtain ⟨h1,h2,h3⟩ := visit_length g s x
  simp [stateEnc,RuntimePrune.mask_length_enc,h1,h2,h3]

theorem scan_time : ComputableInPolyTime scan inputEnc stateEnc := by
  let p := fst paramsEnc maskEnc
  have xs := range.comp ((length_list mergeEnc).comp p.snd')
  exact foldlWith_of_bounded_growth (step := visitIndex) p xs init_time visitIndex_time
    (const 0 (encIn := inputEnc)).polyBounded
    (by intro z s i _; unfold visitIndex; dsimp only; rw [visit_size, Nat.add_zero])

#print axioms scan_time
end PCTSP.RuntimeScan
