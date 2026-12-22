module

public import PCTSP.RuntimeCompactTapeBridgeV9
public import PCTSP.RuntimeQuotaLoopV11

@[expose] public section

/-! A bounded native multiport compiler. For a graph with m original edges,
no light admissible cut carries more than m units. Thus a cap may be clipped
to the even integer 2(m+1), independently of the bit length of its encoding.
We allocate rectangular padding, sending unused copies to harmless zero loops.
This source certifies the tape's polynomial bit complexity. -/
namespace PCTSP.RuntimeMultiPortTape
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeCompactTape (Entry entryEnc)
set_option maxHeartbeats 300000
abbrev Input := RuntimeCompactTape.Input × List ℚ
abbrev inputEnc := encProd RuntimeCompactTape.inputEnc (encList encRat)

def n (p : Input) := RuntimeCompactTape.n p.1
def m (p : Input) := RuntimeCompactTape.m p.1
def b (p : Input) := RuntimeCompactTape.b p.1
def P (p : Input) := 2*(m p+1)
def cap (p : Input) (j : ℕ) : ℕ :=
  ((List.range (P p)).filter fun (i : ℕ) => decide ((i : ℚ) < p.2.getD j 0)).length
def owner (p : Input) (i : ℕ) := RuntimeCompactTape.owner p.1 i
def count (p : Input) (i : ℕ) : ℕ :=
  match owner p i with
  | none => 1
  | some j => cap p j
def center (p : Input) (j : ℕ) := n p + (P p+1)*j
def blockCenter (p : Input) (i : ℕ) :=
  match owner p i with
  | none => i
  | some j => center p j
def port (p : Input) (i a : ℕ) :=
  match owner p i with
  | none => i
  | some j => center p j + 1 + a
def oldEntry (p : Input) (i r : ℕ) : Entry :=
  let ab := (record p.1.1.1 i).1
  let a := r / P p
  let d := r % P p
  if a < count p ab.1 && d < count p ab.2 then
    ((port p ab.1 a,port p ab.2 d),(p.1.2.2.1.getD i 0,
      if decide (blockCenter p ab.1 = blockCenter p ab.2) then 0 else
        p.1.2.2.2.getD i 0 / ((count p ab.1 * count p ab.2 : ℕ) : ℚ)))
  else ((0,0),(0,0))
def spokeEntry (p : Input) (j a : ℕ) : Entry :=
  if decide (a < cap p j) then ((center p j+1+a,center p j),(0,1-RuntimeCompactTape.cutMass p.1 j / (cap p j : ℚ)))
  else ((0,0),(0,0))
def entries (p : Input) : List Entry :=
  ((List.range (m p)).flatMap fun i => (List.range (P p*P p)).map (oldEntry p i)) ++
  ((List.range (b p)).flatMap fun j => (List.range (P p)).map (spokeEntry p j))
def vertexCount (p : Input) := n p+(P p+1)*b p
def blockIndex (p : Input) (i : ℕ) := (i-n p)/(P p+1)
def leafIndex (p : Input) (i : ℕ) := (i-n p) % (P p+1)
def activeLeaf (p : Input) (i : ℕ) : Bool :=
  if decide (n p ≤ i) && decide (i < vertexCount p) then
    decide (0 < leafIndex p i) && decide (leafIndex p i ≤ cap p (blockIndex p i))
  else false
def terminals (p : Input) : Mask :=
  (List.range (vertexCount p)).map fun i => if decide (i < n p) then p.1.1.2.getD i false else activeLeaf p i
def toll (p : Input) : ℚ := ((entries p).map (fun e => e.2.1*e.2.2)).sum + 1
def marked (p : Input) (e : Entry) : ℚ :=
  e.2.1 + (if decide (e.1.1 = e.1.2) then 0 else
    (if activeLeaf p e.1.1 then toll p else 0) + (if activeLeaf p e.1.2 then toll p else 0))
def compile (p : Input) : RuntimeJoinInput.Input :=
  (((vertexCount p,(entries p).map fun e => (e.1,0)),terminals p),
    ((entries p).map (marked p),(entries p).map fun e => e.2.2))
def validCopy (p : Input) (i j : ℕ) : Bool :=
  let ab := (record p.1.1.1 i).1
  decide (j / P p < count p ab.1 && j % P p < count p ab.2)
def flatIndex (p : Input) (i j : ℕ) := (P p*P p)*i+j
def selectedCopy (p : Input) (s : Mask) (i j : ℕ) := validCopy p i j && s.getD (flatIndex p i j) false
def parityBit (p : Input) (s : Mask) (i : ℕ) : Bool :=
  decide (((List.range (P p*P p)).filter (selectedCopy p s i)).length % 2 = 1)
def parityMask (p : Input) (s : Mask) : Mask := (List.range (m p)).map (parityBit p s)
def solve (K : RuntimeJoinInput.KBound) (p : Input) : Mask :=
  parityMask p (RuntimeJoinInput.join K (compile p))

theorem n_time : ComputableInPolyTime n inputEnc encUnary := RuntimeCompactTape.n_time.comp (fst _ _)
theorem m_time : ComputableInPolyTime m inputEnc encUnary := RuntimeCompactTape.m_time.comp (fst _ _)
theorem b_time : ComputableInPolyTime b inputEnc encUnary := RuntimeCompactTape.b_time.comp (fst _ _)
theorem P_time : ComputableInPolyTime P inputEnc encUnary := unary_mul' (const 2) (unary_add' m_time (const 1))
theorem cap_time : ComputableInPolyTime (fun x : Input × ℕ => cap x.1 x.2)
    (encProd inputEnc encUnary) encUnary := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) encUnary)
  let a := rat_natCast.comp (unary_to_binary.comp x.snd')
  let b := listGetDWithInput x.fst'.fst'.snd' x.fst'.snd' (0:ℚ)
  exact (length_list encUnary).comp (filterWithInput (test := fun p (i : ℕ) => decide ((i:ℚ) < p.1.2.getD p.2 0))
    (range.comp (P_time.comp (fst _ _))) (rat_lt' a b))
theorem owner_time : ComputableInPolyTime (fun x : Input × ℕ => owner x.1 x.2)
    (encProd inputEnc encUnary) (encSilentOption encUnary) :=
  RuntimeCompactTape.owner_time.comp ((fst _ _).fst'.prod (snd _ _))
theorem count_time : ComputableInPolyTime (fun x : Input × ℕ => count x.1 x.2)
    (encProd inputEnc encUnary) encUnary := by
  let o := owner_time
  let j := optionGetDWithInput o (const 0)
  exact ((optionIsSome o).ite (cap_time.comp ((fst _ _).prod j)) (const 1)).of_enc_eq
    fun x => by rcases x with ⟨p,i⟩; cases h : owner p i <;> simp [count,h,Function.comp_def]
theorem center_time : ComputableInPolyTime (fun x : Input × ℕ => center x.1 x.2)
    (encProd inputEnc encUnary) encUnary := by
  let p := fst inputEnc encUnary
  exact unary_add' (n_time.comp p) (unary_mul' (unary_add' (P_time.comp p) (const 1)) (snd _ _))
theorem blockCenter_time : ComputableInPolyTime (fun x : Input × ℕ => blockCenter x.1 x.2)
    (encProd inputEnc encUnary) encUnary := by
  let o := owner_time
  let j := optionGetDWithInput o (const 0)
  exact ((optionIsSome o).ite (center_time.comp ((fst _ _).prod j)) (snd _ _)).of_enc_eq
    fun x => by rcases x with ⟨p,i⟩; cases h : owner p i <;> simp [blockCenter,h,Function.comp_def]
theorem port_time : ComputableInPolyTime (fun x : (Input × ℕ) × ℕ => port x.1.1 x.1.2 x.2)
    (encProd (encProd inputEnc encUnary) encUnary) encUnary := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) encUnary)
  let o := owner_time.comp x.fst'
  let j := optionGetDWithInput o (const 0)
  have c := center_time.comp (x.fst'.fst'.prod j)
  exact ((optionIsSome o).ite (unary_add' (unary_add' c (const 1)) x.snd') x.fst'.snd').of_enc_eq
    fun x => by rcases x with ⟨⟨p,i⟩,a⟩; cases h : owner p i <;> simp [port,h,Function.comp_def]
theorem oldEntry_time : ComputableInPolyTime (fun x : (Input × ℕ) × ℕ => oldEntry x.1.1 x.1.2 x.2)
    (encProd (encProd inputEnc encUnary) encUnary) entryEnc := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) encUnary)
  let p := x.fst'.fst'
  let i := x.fst'.snd'
  let pp := P_time.comp p
  have ab := (record_time.comp (p.fst'.fst'.fst'.prod i)).fst'
  have a := unary_div' x.snd' pp
  have d := unary_mod' x.snd' pp
  have ca := count_time.comp (p.prod ab.fst')
  have cd := count_time.comp (p.prod ab.snd')
  have pa := port_time.comp ((p.prod ab.fst').prod a)
  have pd := port_time.comp ((p.prod ab.snd').prod d)
  have c := listGetDWithInput p.fst'.snd'.snd'.fst' i (0:ℚ)
  have z := listGetDWithInput p.fst'.snd'.snd'.snd' i (0:ℚ)
  have den := rat_natCast.comp (unary_to_binary.comp (unary_mul' ca cd))
  have a0 := blockCenter_time.comp (p.prod ab.fst')
  have d0 := blockCenter_time.comp (p.prod ab.snd')
  exact (bool_and' (unary_lt' a ca) (unary_lt' d cd)).ite
    ((pa.prod pd).prod (c.prod ((a0.decide_eq' d0).ite (const 0) (rat_div' z den)))) (const ((0,0),(0,0)))

theorem spokeEntry_time : ComputableInPolyTime (fun x : (Input × ℕ) × ℕ => spokeEntry x.1.1 x.1.2 x.2)
    (encProd (encProd inputEnc encUnary) encUnary) entryEnc := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) encUnary)
  let p := x.fst'.fst'
  let j := x.fst'.snd'
  have a := center_time.comp x.fst'
  have c := cap_time.comp x.fst'
  have v := RuntimeCompactTape.cutMass_time.comp (p.fst'.prod j)
  have den := rat_natCast.comp (unary_to_binary.comp c)
  exact (unary_lt' x.snd' c).ite
    (((unary_add' (unary_add' a (const 1)) x.snd').prod a).prod
      ((const (encOut := encRat) 0).prod (rat_sub' (const 1) (rat_div' v den)))) (const ((0,0),(0,0)))

theorem entries_time : ComputableInPolyTime entries inputEnc (encList entryEnc) := by
  have pp := P_time.comp (fst inputEnc encUnary)
  have old := flatMapWithInput (f := fun p i => (List.range (P p*P p)).map (oldEntry p i))
    (range.comp m_time) (listTabulate (unary_mul' pp pp) oldEntry_time)
  have spokes := flatMapWithInput (f := fun p j => (List.range (P p)).map (spokeEntry p j))
    (range.comp b_time) (listTabulate pp spokeEntry_time)
  exact (listAppend entryEnc).comp (old.prod spokes)
theorem vertexCount_time : ComputableInPolyTime vertexCount inputEnc encUnary :=
  unary_add' n_time (unary_mul' (unary_add' P_time (const 1)) b_time)
theorem blockIndex_time : ComputableInPolyTime (fun x : Input × ℕ => blockIndex x.1 x.2)
    (encProd inputEnc encUnary) encUnary := by
  let p := fst inputEnc encUnary
  let i := snd inputEnc encUnary
  exact unary_div' (unary_sub' i (n_time.comp p)) (unary_add' (P_time.comp p) (const 1))

theorem leafIndex_time : ComputableInPolyTime (fun x : Input × ℕ => leafIndex x.1 x.2)
    (encProd inputEnc encUnary) encUnary := by
  let p := fst inputEnc encUnary
  let i := snd inputEnc encUnary
  exact unary_mod' (unary_sub' i (n_time.comp p)) (unary_add' (P_time.comp p) (const 1))

set_option maxHeartbeats 1500000 in
theorem portCap_time : ComputableInPolyTime (fun x : Input × ℕ => cap x.1 (blockIndex x.1 x.2))
    (encProd inputEnc encUnary) encUnary := by
  let ea := encProd inputEnc encUnary
  have pair : ComputableInPolyTime (fun x : Input × ℕ => (x.1,blockIndex x.1 x.2)) ea ea :=
    (fst inputEnc encUnary).prod blockIndex_time
  change ComputableInPolyTime ((fun x : Input × ℕ => cap x.1 x.2) ∘
    (fun x : Input × ℕ => (x.1,blockIndex x.1 x.2))) ea encUnary
  exact cap_time.comp pair

theorem activeLeaf_time : ComputableInPolyTime (fun x : Input × ℕ => activeLeaf x.1 x.2)
    (encProd inputEnc encUnary) encBool := by
  let p := fst inputEnc encUnary
  let i := snd inputEnc encUnary
  let n' := n_time.comp p
  exact (bool_and' (unary_le' n' i) (unary_lt' i (vertexCount_time.comp p))).ite
    (bool_and' (unary_lt' (const 0) leafIndex_time) (unary_le' leafIndex_time portCap_time)) (const false)
theorem terminalBit_time : ComputableInPolyTime (fun x : Input × ℕ => if decide (x.2 < n x.1) then x.1.1.1.2.getD x.2 false else activeLeaf x.1 x.2)
    (encProd inputEnc encUnary) encBool := by
  let p := fst inputEnc encUnary
  let i := snd inputEnc encUnary
  exact (unary_lt' i (n_time.comp p)).ite (listGetDWithInput p.fst'.fst'.snd' i false) activeLeaf_time
theorem terminals_time : ComputableInPolyTime terminals inputEnc maskEnc :=
  listTabulate vertexCount_time terminalBit_time
theorem toll_time : ComputableInPolyTime toll inputEnc encRat :=
  rat_add' (rat_sum.comp ((map (rat_mul.comp (snd _ _))).comp entries_time)) (const 1)
theorem marked_time : ComputableInPolyTime (fun x : Input × Entry => marked x.1 x.2)
    (encProd inputEnc entryEnc) encRat := by
  let p := fst inputEnc entryEnc
  let e := snd inputEnc entryEnc
  let a := e.fst'.fst'
  let d := e.fst'.snd'
  let t := toll_time.comp p
  have ca := (activeLeaf_time.comp (p.prod a)).ite t (const 0)
  have cd := (activeLeaf_time.comp (p.prod d)).ite t (const 0)
  exact rat_add' e.snd'.fst' ((a.decide_eq' d).ite (const 0) (rat_add' ca cd))
theorem compile_time : ComputableInPolyTime compile inputEnc RuntimeJoinInput.inputEnc := by
  have es := (map ((fst _ _).prod (const (encOut := encNat) 0))).comp entries_time
  have c := mapWithInput entries_time marked_time
  have z := (map ((snd _ _).snd')).comp entries_time
  exact ((vertexCount_time.prod es).prod terminals_time).prod (c.prod z)

theorem validCopy_time : ComputableInPolyTime (fun x : (Input × ℕ) × ℕ => validCopy x.1.1 x.1.2 x.2)
    (encProd (encProd inputEnc encUnary) encUnary) encBool := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) encUnary)
  let p := x.fst'.fst'
  let i := x.fst'.snd'
  let pp := P_time.comp p
  have ab := (record_time.comp (p.fst'.fst'.fst'.prod i)).fst'
  have a := unary_div' x.snd' pp
  have d := unary_mod' x.snd' pp
  have ca := count_time.comp (p.prod ab.fst')
  have cd := count_time.comp (p.prod ab.snd')
  exact bool_and' (unary_lt' a ca) (unary_lt' d cd)
theorem flatIndex_time : ComputableInPolyTime (fun x : (Input × ℕ) × ℕ => flatIndex x.1.1 x.1.2 x.2)
    (encProd (encProd inputEnc encUnary) encUnary) encUnary := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) encUnary)
  let pp := P_time.comp x.fst'.fst'
  exact unary_add' (unary_mul' (unary_mul' pp pp) x.fst'.snd') x.snd'

abbrev copyEnc := encProd (encProd (encProd inputEnc maskEnc) encUnary) encUnary
theorem copyArgs_time : ComputableInPolyTime (fun x : ((Input × Mask) × ℕ) × ℕ => ((x.1.1.1,x.1.2),x.2))
    copyEnc (encProd (encProd inputEnc encUnary) encUnary) := by
  let x := id' (encIn := copyEnc)
  exact (x.fst'.fst'.fst'.prod x.fst'.snd').prod x.snd'

set_option maxHeartbeats 1500000 in
theorem selectedCopy_time : ComputableInPolyTime (fun x : ((Input × Mask) × ℕ) × ℕ => selectedCopy x.1.1.1 x.1.1.2 x.1.2 x.2)
    copyEnc encBool := by
  let x := id' (encIn := copyEnc)
  have f : ComputableInPolyTime
      ((fun y : (Input × ℕ) × ℕ => validCopy y.1.1 y.1.2 y.2) ∘
        (fun x : ((Input × Mask) × ℕ) × ℕ => ((x.1.1.1,x.1.2),x.2))) copyEnc encBool :=
    validCopy_time.comp copyArgs_time
  have k : ComputableInPolyTime
      ((fun y : (Input × ℕ) × ℕ => flatIndex y.1.1 y.1.2 y.2) ∘
        (fun x : ((Input × Mask) × ℕ) × ℕ => ((x.1.1.1,x.1.2),x.2))) copyEnc encUnary :=
    flatIndex_time.comp copyArgs_time
  have h := bool_and' f (listGetDWithInput x.fst'.fst'.snd' k false)
  exact h

theorem parityBit_time : ComputableInPolyTime (fun x : (Input × Mask) × ℕ => parityBit x.1.1 x.1.2 x.2)
    (encProd (encProd inputEnc maskEnc) encUnary) encBool := by
  let pp := P_time.comp (fst (encProd inputEnc maskEnc) encUnary).fst'
  have hlist : ComputableInPolyTime (fun x : (Input × Mask) × ℕ => List.range (P x.1.1 * P x.1.1))
      (encProd (encProd inputEnc maskEnc) encUnary) (encList encUnary) := range.comp (unary_mul' pp pp)
  have hfilter : ComputableInPolyTime (fun x : (Input × Mask) × ℕ => (List.range (P x.1.1 * P x.1.1)).filter (selectedCopy x.1.1 x.1.2 x.2))
      (encProd (encProd inputEnc maskEnc) encUnary) (encList encUnary) := filterWithInput hlist selectedCopy_time
  have count := (length_list encUnary).comp hfilter
  exact (unary_mod' count (const 2)).decide_eq' (const 1)
theorem parityMask_time : ComputableInPolyTime (fun x : Input × Mask => parityMask x.1 x.2)
    (encProd inputEnc maskEnc) maskEnc :=
  listTabulate (m_time.comp (fst _ _)) parityBit_time

theorem solve_time (K : RuntimeJoinInput.KBound) : ComputableInPolyTime (solve K) inputEnc maskEnc := by
  have h : ComputableInPolyTime (fun p : Input => RuntimeJoinInput.join K (compile p)) inputEnc maskEnc :=
    (RuntimeJoinInput.join_time K).comp compile_time
  have hj : ComputableInPolyTime (fun p : Input => (p,RuntimeJoinInput.join K (compile p))) inputEnc
      (encProd inputEnc maskEnc) := (id' (encIn := inputEnc)).prod h
  change ComputableInPolyTime ((fun x : Input × Mask => parityMask x.1 x.2) ∘
    (fun p : Input => (p,RuntimeJoinInput.join K (compile p)))) inputEnc maskEnc
  exact parityMask_time.comp hj

#print axioms compile_time
#print axioms solve_time
end PCTSP.RuntimeMultiPortTape
