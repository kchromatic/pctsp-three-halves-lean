module

public import PCTSP.RuntimeReachV9
public import PCTSP.RuntimeGraphOpsV9
public import PCTSP.ExecutableRestoreV8

@[expose] public section

/-! Raw deterministic forest restoration.
For every forest edge inside a maximal light block, compute one of the
two sides after deleting the edge. Insert the edge iff the fixed exterior
has odd cut parity on that side. The output mask is updated block by
block, with constant width for every input. -/
namespace PCTSP.RuntimeRestore
set_option maxHeartbeats 1000000
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps

abbrev sideInputEnc := encProd reachParamsEnc encUnary
abbrev RepairCore := Net × (Mask × Mask)
abbrev repairCoreEnc := encProd netEnc (encProd maskEnc maskEnc)
abbrev RepairInput := (ReachParams × Mask) × Mask
abbrev repairInputEnc := encProd (encProd reachParamsEnc maskEnc) maskEnc
abbrev RestoreInput := ReachParams × (List Mask × Mask)
abbrev restoreInputEnc := encProd reachParamsEnc (encProd (encList maskEnc) maskEnc)

/-- Side of a labelled forest edge in the forest with this edge erased. -/
def edgeSide (g : Net) (F : Mask) (i : ℕ) : Mask :=
  reach g (maskErase F i) (singletonMask g.1 (record g i).1.2)

theorem edgeSide_time : ComputableInPolyTime (fun z : ReachParams × ℕ => edgeSide z.1.1 z.1.2 z.2)
    sideInputEnc maskEnc := by
  have p := fst reachParamsEnc encUnary
  have i := snd reachParamsEnc encUnary
  have d := (record_time.comp (p.fst'.prod i)).fst'.snd'
  have r := singletonMask_time.comp (p.fst'.fst'.prod d)
  have f := maskErase_time.comp (p.snd'.prod i)
  exact reach_time.comp ((p.fst'.prod f).prod r)

def keepInterior (p : RepairCore) (i : ℕ) : Bool :=
  p.2.1.getD i false &&
    decide (maskCount (maskAnd p.2.2 (cutMask p.1 (edgeSide p.1 p.2.1 i))) % 2 = 1)

/-- The core keeps exterior edges and chooses the unique forest repair
on the interior edge set. It makes no calls to a parity-join solver. -/
def repairCore (p : RepairCore) : Mask :=
  maskOr p.2.2 ((List.range p.2.1.length).map (keepInterior p))

theorem keepInterior_time :
    ComputableInPolyTime (fun z : RepairCore × ℕ => keepInterior z.1 z.2)
      (encProd repairCoreEnc encUnary) encBool := by
  have p := fst repairCoreEnc encUnary
  have i := snd repairCoreEnc encUnary
  have side := edgeSide_time.comp ((p.fst'.prod p.snd'.fst').prod i)
  have cut := cutMask_time.comp (p.fst'.prod side)
  have count := maskCount_time.comp (maskAnd_time.comp (p.snd'.snd'.prod cut))
  have odd := (unary_mod' count (const 2)).decide_eq' (const 1)
  exact bool_and.comp ((listGetDWithInput p.snd'.fst' i false).prod odd)

theorem repairCore_time : ComputableInPolyTime repairCore repairCoreEnc maskEnc := by
  have x := id' (encIn := repairCoreEnc)
  have inner := listTabulate (g := keepInterior) ((length_list encBool).comp x.snd'.fst') keepInterior_time
  exact maskOr_time.comp (x.snd'.snd'.prod inner)

/-- For `p=(graph,forest)`, `repairBlock p x C` keeps exactly the
exterior of x and restores the parity inside the block C. -/
def repairBlock (p : ReachParams) (x C : Mask) : Mask :=
  let interior := internalMask p.1 C
  let F := maskAnd p.2 interior
  let O := maskDiff x interior
  repairCore (p.1,(F,O))

theorem repairBlock_time : ComputableInPolyTime
    (fun z : RepairInput => repairBlock z.1.1 z.1.2 z.2)
    repairInputEnc maskEnc := by
  have z := id' (encIn := repairInputEnc)
  have g := z.fst'.fst'.fst'
  have inner := internalMask_time.comp (g.prod z.snd')
  have F := maskAnd_time.comp (z.fst'.fst'.snd'.prod inner)
  have O := maskDiff_time.comp (z.fst'.snd'.prod inner)
  exact repairCore_time.comp (g.prod (F.prod O))

theorem repairBlock_length (p : ReachParams) (x C : Mask) :
    (repairBlock p x C).length = x.length := by simp [repairBlock,repairCore]

def restore (p : RestoreInput) : Mask :=
  p.2.1.foldl (repairBlock p.1) p.2.2

/-- Uniform multitape polynomial time for restoration of every explicitly
listed block. Fixed-width edge masks certify all intermediate sizes,
including malformed raw inputs. -/
theorem restore_time : ComputableInPolyTime restore restoreInputEnc maskEnc := by
  have p := id' (encIn := restoreInputEnc)
  have hg (z : RestoreInput) (s C : Mask) : (maskEnc (repairBlock z.1 s C)).length ≤
      (maskEnc s).length+0 := by
    simp only [RuntimePrune.mask_length_enc,repairBlock_length,Nat.add_zero,le_refl]
  exact foldlWith_of_bounded_growth (step := repairBlock) (encP := reachParamsEnc)
    (encA := maskEnc) (encB := maskEnc) (encL := encList maskEnc)
    p.fst' p.snd'.fst' p.snd'.snd' repairBlock_time
    (const 0 (encIn := restoreInputEnc) (encOut := encUnary)).polyBounded
    (fun z s C _ => hg z s C)

#print axioms edgeSide_time
#print axioms restore_time
end PCTSP.RuntimeRestore
