module

public import PCTSP.RuntimeDiscountedDirectionV10

@[expose] public section

/-! Build a compatible zero-length forest by considering regions in increasing
cardinality and accepting zero edges only between distinct components. -/
namespace PCTSP.RuntimeZeroForest
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
set_option maxHeartbeats 1500000

abbrev Input := Net × (List Mask × List ℚ)
abbrev inputEnc := encProd netEnc (encProd (encList maskEnc) ratListEnc)
abbrev Level := Input × ℕ
abbrev levelEnc := encProd inputEnc encUnary

def containsEdge (g : Net) (j i : ℕ) (C : Mask) : Bool :=
  decide (maskCount C = j) && (internalMask g C).getD i false

def eligible (p : Level) (i : ℕ) : Bool :=
  decide (p.1.2.2.getD i 0 = 0) && p.1.2.1.any (containsEdge p.1.1 p.2 i)

def add (p : Level) (D : Mask) (i : ℕ) : Mask :=
  let ab := (record p.1.1 i).1
  if eligible p i && !(RuntimeRestore.reach p.1.1 D (singletonMask p.1.1.1 ab.2)).getD ab.1 false
  then maskInsert D i else D

def stage (p : Input) (D : Mask) (j : ℕ) : Mask :=
  (List.range p.1.2.length).foldl (add (p,j)) D

def build (p : Input) : Mask :=
  (List.range (p.1.1+1)).foldl (stage p) (emptyMask p.1.2.length)

theorem containsEdge_time : ComputableInPolyTime (fun z : (Level × ℕ) × Mask =>
    containsEdge z.1.1.1.1 z.1.1.2 z.1.2 z.2)
    (encProd (encProd levelEnc encUnary) maskEnc) encBool := by
  let z := id' (encIn := encProd (encProd levelEnc encUnary) maskEnc)
  exact bool_and.comp
    (((maskCount_time.comp z.snd').decide_eq' z.fst'.fst'.snd').prod
     (listGetDWithInput (internalMask_time.comp (z.fst'.fst'.fst'.fst'.prod z.snd')) z.fst'.snd' false))

theorem eligible_time : ComputableInPolyTime (fun z : Level × ℕ => eligible z.1 z.2)
    (encProd levelEnc encUnary) encBool := by
  let z := id' (encIn := encProd levelEnc encUnary)
  exact bool_and.comp
    (((listGetDWithInput z.fst'.fst'.snd'.snd' z.snd' (0:ℚ)).decide_eq' (const 0)).prod
      (anyWithInput (test := fun p C => containsEdge p.1.1.1 p.1.2 p.2 C)
        z.fst'.fst'.snd'.fst' containsEdge_time))

theorem add_time : ComputableInPolyTime (fun z : (Level × Mask) × ℕ => add z.1.1 z.1.2 z.2)
    (encProd (encProd levelEnc maskEnc) encUnary) maskEnc := by
  let z := id' (encIn := encProd (encProd levelEnc maskEnc) encUnary)
  let g := z.fst'.fst'.fst'.fst'
  let D := z.fst'.snd'
  let i := z.snd'
  have ab := (record_time.comp (g.prod i)).fst'
  have re := RuntimeRestore.reach_time.comp ((g.prod D).prod
    (singletonMask_time.comp (g.fst'.prod ab.snd')))
  exact (bool_and.comp ((eligible_time.comp (z.fst'.fst'.prod i)).prod
    (bool_not.comp (listGetDWithInput re ab.fst' false)))).ite
    (maskInsert_time.comp (D.prod i)) D

@[simp] theorem add_length (p : Level) (D : Mask) (i : ℕ) : (add p D i).length = D.length := by
  unfold add
  dsimp only
  split <;> simp

theorem stage_time : ComputableInPolyTime (fun z : (Input × Mask) × ℕ => stage z.1.1 z.1.2 z.2)
    (encProd (encProd inputEnc maskEnc) encUnary) maskEnc := by
  let z := id' (encIn := encProd (encProd inputEnc maskEnc) encUnary)
  exact foldlWith_of_bounded_growth (step := add)
    (z.fst'.fst'.prod z.snd') (range.comp ((length_list edgeEnc).comp z.fst'.fst'.fst'.snd'))
    z.fst'.snd' add_time (const 0 (encOut := encUnary)).polyBounded
    (by intro a D i _; simp [RuntimePrune.mask_length_enc])

@[simp] theorem stage_length (p : Input) (D : Mask) (j : ℕ) : (stage p D j).length = D.length := by
  unfold stage
  generalize List.range p.1.2.length = es
  induction es generalizing D with
  | nil => rfl
  | cons i es ih => simp [ih]

theorem build_time : ComputableInPolyTime build inputEnc maskEnc := by
  let p := id' (encIn := inputEnc)
  exact foldlWith_of_bounded_growth (step := stage) p
    (range.comp (unary_add' p.fst'.fst' (const 1)))
    (emptyMask_time.comp ((length_list edgeEnc).comp p.fst'.snd')) stage_time
    ((const 0 (encIn := inputEnc) (encOut := encUnary)).polyBounded)
    (by intro a D j _; simp [RuntimePrune.mask_length_enc])

#print axioms build_time
end PCTSP.RuntimeZeroForest
