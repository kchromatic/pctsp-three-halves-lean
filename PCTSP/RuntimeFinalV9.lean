module

public import PCTSP.RuntimeScanV9
public import PCTSP.RuntimeEulerV8

@[expose] public section

namespace PCTSP.RuntimeFinal
set_option maxHeartbeats 1500000
open WTAP.Frontier.Flow WTAP.Frontier.ParityCut Turing.MultiTapeTM ComputableInPolyTime RuntimeGraphOps

abbrev MarkInput := Net × (Mask × Mask)
abbrev markInputEnc := encProd netEnc (encProd maskEnc maskEnc)

def incident (g : Net) (J : Mask) (i e : ℕ) : Bool :=
  let ab := (record g e).1
  J.getD e false && (decide (ab.1 = i) || decide (ab.2 = i))

def hasIncident (g : Net) (J : Mask) (i : ℕ) : Bool :=
  ((List.range g.2.length).find? (incident g J i)).isSome

/-- All first-tree vertices and endpoints of the returned join. -/
def marks (g : Net) (K J : Mask) : Mask :=
  (List.range g.1).map fun i => K.getD i false || hasIncident g J i

theorem incident_time : ComputableInPolyTime
    (fun p : ((Net × Mask) × ℕ) × ℕ => incident p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encProd (encProd graphMaskEnc encUnary) encUnary) encBool := by
  let p := fst (encProd graphMaskEnc encUnary) encUnary
  let j := snd (encProd graphMaskEnc encUnary) encUnary
  have ab := (record_time.comp (p.fst'.fst'.prod j)).fst'
  have a := ab.fst'.decide_eq' p.snd'
  have b := ab.snd'.decide_eq' p.snd'
  exact bool_and.comp ((listGetDWithInput p.fst'.snd' j false).prod (bool_or.comp (a.prod b)))

theorem hasIncident_time : ComputableInPolyTime
    (fun p : (Net × Mask) × ℕ => hasIncident p.1.1 p.1.2 p.2)
    (encProd graphMaskEnc encUnary) encBool := by
  let p := id' (encIn := encProd graphMaskEnc encUnary)
  exact optionIsSome (findWithInput (range.comp ((length_list edgeEnc).comp p.fst'.fst'.snd'))
    incident_time)

theorem marks_time : ComputableInPolyTime (fun p : MarkInput => marks p.1 p.2.1 p.2.2)
    markInputEnc maskEnc := by
  let p := fst markInputEnc encUnary
  let i := snd markInputEnc encUnary
  have d := hasIncident_time.comp ((p.fst'.prod p.snd'.snd').prod i)
  exact listTabulate (fst netEnc (encProd maskEnc maskEnc) |>.fst')
    (bool_or.comp ((listGetDWithInput p.snd'.fst' i false).prod d))

@[simp] theorem marks_length (g : Net) (K J : Mask) : (marks g K J).length = g.1 := by simp [marks]

/-- Unite precisely the final growth parts intersecting the required marks. -/
def survivorStep (R A C : Mask) : Mask :=
  if maskDisjoint C R then A else maskOr A C
def survivors (R : Mask) (ps : List Mask) : Mask :=
  ps.foldl (survivorStep R) (emptyMask R.length)

theorem survivorStep_time : ComputableInPolyTime
    (fun p : (Mask × Mask) × Mask => survivorStep p.1.1 p.1.2 p.2)
    (encProd maskPairEnc maskEnc) maskEnc := by
  let p := id' (encIn := encProd maskPairEnc maskEnc)
  exact (maskDisjoint_time.comp (p.snd'.prod p.fst'.fst')).ite p.fst'.snd'
    (maskOr_time.comp (p.fst'.snd'.prod p.snd'))

@[simp] theorem survivorStep_length (R A C : Mask) : (survivorStep R A C).length = A.length := by
  unfold survivorStep; split <;> simp

theorem survivors_time : ComputableInPolyTime (fun p : Mask × List Mask => survivors p.1 p.2)
    (encProd maskEnc (encList maskEnc)) maskEnc := by
  let p := fst maskEnc (encList maskEnc)
  have st := emptyMask_time.comp ((length_list encBool).comp p)
  exact foldlWith_of_bounded_growth (step:=survivorStep) p (snd _ _) st survivorStep_time
    (const 0 (encIn := encProd maskEnc (encList maskEnc))).polyBounded
    (by intro z s i _; simp [RuntimePrune.mask_length_enc])

def multiplicities (B J F : Mask) : List ℕ :=
  (List.range B.length).map fun i => (B.getD i false).toNat + (J.getD i false).toNat +
      2*(F.getD i false).toNat

abbrev multInputEnc := encProd maskEnc (encProd maskEnc maskEnc)

theorem multiplicities_time : ComputableInPolyTime (fun p : Mask × (Mask × Mask) =>
    multiplicities p.1 p.2.1 p.2.2) multInputEnc RuntimeEuler.multiplicityEnc := by
  let p := fst multInputEnc encUnary
  let i := snd multInputEnc encUnary
  have a := bool_toUnary.comp (listGetDWithInput p.fst' i false)
  have b := bool_toUnary.comp (listGetDWithInput p.snd'.fst' i false)
  have d := bool_toUnary.comp (listGetDWithInput p.snd'.snd' i false)
  exact listTabulate ((length_list encBool).comp (fst _ _))
    (unary_add' (unary_add' a b) (unary_mul' (const 2) d))

@[simp] theorem multiplicities_length (B J F : Mask) : (multiplicities B J F).length = B.length := by
  simp [multiplicities]

abbrev Input := ((Net × ℕ) × (List RuntimeScan.Merge × (List Mask × List Mask))) ×
  (Mask × (Mask × Mask))
abbrev inputEnc := encProd (encProd (encProd netEnc encUnary)
  (encProd (encList RuntimeScan.mergeEnc) (encProd (encList maskEnc) (encList maskEnc))))
  (encProd maskEnc (encProd maskEnc maskEnc))

def net (p : Input) := p.1.1.1
def root (p : Input) := p.1.1.2
def log (p : Input) := p.1.2.1
def frozen (p : Input) := p.1.2.2.1
def parts (p : Input) := p.1.2.2.2
def firstTree (p : Input) := p.2.2.1
def joinMask (p : Input) := p.2.2.2
def firstVertices (p : Input) := p.2.1
def marked (p : Input) : Mask := marks (net p) (firstVertices p) (joinMask p)
def scan (p : Input) := RuntimeScan.scan ((net p,log p),marked p)
def liveVertices (p : Input) := survivors (marked p) (parts p)
def prune (p : Input) := RuntimeRootPrune.prune (((net p,marked p),frozen p),(liveVertices p,(scan p).2.1))
def mult (p : Input) := multiplicities (firstTree p) (joinMask p) (prune p).2

abbrev Output := Mask × (List ℕ × RuntimeEuler.Route)
abbrev outputEnc := encProd maskEnc (encProd RuntimeEuler.multiplicityEnc RuntimeEuler.routeEnc)

def finish (p : Input) : Output :=
  ((prune p).1,(mult p,RuntimeEuler.decodePCTSP (net p,(mult p,root p))))

theorem marked_time : ComputableInPolyTime marked inputEnc maskEnc := by
  let p := id' (encIn := inputEnc)
  exact marks_time.comp (p.fst'.fst'.fst'.prod (p.snd'.fst'.prod p.snd'.snd'.snd'))

theorem scan_time : ComputableInPolyTime scan inputEnc RuntimeScan.stateEnc := by
  let p := id' (encIn := inputEnc)
  exact RuntimeScan.scan_time.comp ((p.fst'.fst'.fst'.prod p.fst'.snd'.fst').prod marked_time)

theorem liveVertices_time : ComputableInPolyTime liveVertices inputEnc maskEnc := by
  let p := id' (encIn := inputEnc)
  exact survivors_time.comp (marked_time.prod p.fst'.snd'.snd'.snd')

theorem prune_time : ComputableInPolyTime prune inputEnc RuntimeRootPrune.stateEnc := by
  let p := id' (encIn := inputEnc)
  exact RuntimeRootPrune.prune_time.comp (((p.fst'.fst'.fst'.prod marked_time).prod
    p.fst'.snd'.snd'.fst').prod (liveVertices_time.prod scan_time.snd'.fst'))

theorem mult_time : ComputableInPolyTime mult inputEnc RuntimeEuler.multiplicityEnc := by
  let p := id' (encIn := inputEnc)
  exact multiplicities_time.comp (p.snd'.snd'.fst'.prod (p.snd'.snd'.snd'.prod prune_time.snd'))

theorem finish_time : ComputableInPolyTime finish inputEnc outputEnc := by
  let p := id' (encIn := inputEnc)
  exact prune_time.fst'.prod (mult_time.prod (RuntimeEuler.decodePCTSP_time.comp
    (p.fst'.fst'.fst'.prod (mult_time.prod p.fst'.fst'.snd'))))

#print axioms finish_time
end PCTSP.RuntimeFinal
