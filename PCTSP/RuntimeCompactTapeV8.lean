module

public import PCTSP.RuntimeCompactJoinV8
public import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-! Native construction of the split graph from a graph tape, disjoint
block masks, and rational vectors. The first n vertex IDs are original
vertices (now isolated when contracted); each block has two subsequent
ports. The unused vertex IDs need not be compacted. -/
namespace PCTSP.RuntimeCompactTape
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow
open WTAP.Frontier.ParityCut
open PCTSP.RuntimeJoinInput (KBound)

abbrev Input := (Net × Mask) × (List Mask × (List ℚ × List ℚ))
abbrev inputEnc := encProd (encProd netEnc maskEnc)
  (encProd (encList maskEnc) (encProd (encList encRat) (encList encRat)))
abbrev Entry := (ℕ × ℕ) × (ℚ × ℚ)
abbrev entryEnc := encProd (encProd encUnary encUnary) (encProd encRat encRat)
abbrev Pair := Bool × Bool
abbrev pairEnc := encProd encBool encBool

def n (p : Input) := p.1.1.1
def m (p : Input) := p.1.1.2.length
def b (p : Input) := p.2.1.length
def contains (p : Input) (i j : ℕ) : Bool := (p.2.1.getD j []).getD i false
def owner (p : Input) (i : ℕ) : Option ℕ :=
  (List.range (b p)).find? (contains p i)
def port (p : Input) (i : ℕ) (s : Bool) : ℕ :=
  match owner p i with
  | none => i
  | some j => n p + 2*j + s.toNat
def pairPorts : List Pair := [(false,false),(false,true),(true,false),(true,true)]

def oldEntry (p : Input) (i : ℕ) (ab : Pair) : Entry :=
  let e := (record p.1.1 i).1
  let a := port p e.1 ab.1
  let d := port p e.2 ab.2
  ((a,d),(p.2.2.1.getD i 0,if port p e.1 false = port p e.2 false then 0 else
    p.2.2.2.getD i 0 / 4))

def crossing (p : Input) (j i : ℕ) : Bool :=
  let e := (record p.1.1 i).1
  !(decide (contains p e.1 j = contains p e.2 j))

def cutMass (p : Input) (j : ℕ) : ℚ :=
  ((List.range (m p)).map fun i => if crossing p j i then p.2.2.2.getD i 0 else 0).sum

def pairEntry (p : Input) (j : ℕ) : Entry :=
  let a := n p + 2*j
  ((a,a+1),(0,1-cutMass p j / 2))

def entries (p : Input) : List Entry :=
  ((List.range (m p)).flatMap fun i => pairPorts.map (oldEntry p i)) ++
    (List.range (b p)).map (pairEntry p)

def terminals (p : Input) : Mask :=
  p.1.2 ++ List.replicate (2*b p) true

def toll (p : Input) : ℚ := ((entries p).map (fun e => e.2.1*e.2.2)).sum + 1

def marked (p : Input) (e : Entry) : ℚ :=
  e.2.1 + (if e.1.1 = e.1.2 then 0 else
    (if n p ≤ e.1.1 then toll p else 0) + (if n p ≤ e.1.2 then toll p else 0))

def compile (p : Input) : RuntimeJoinInput.Input :=
  (((n p+2*b p,(entries p).map fun e => (e.1,0)),terminals p),
    ((entries p).map (marked p),(entries p).map fun e => e.2.2))

def solve (K : KBound) (p : Input) : Mask := RuntimeJoinInput.join K (compile p)

theorem n_time : ComputableInPolyTime n inputEnc encUnary := (id' (encIn := inputEnc)).fst'.fst'.fst'
theorem m_time : ComputableInPolyTime m inputEnc encUnary :=
  (length_list edgeEnc).comp (id' (encIn := inputEnc)).fst'.fst'.snd'
theorem b_time : ComputableInPolyTime b inputEnc encUnary :=
  (length_list maskEnc).comp (id' (encIn := inputEnc)).snd'.fst'

theorem contains_time : ComputableInPolyTime (fun x : (Input × ℕ) × ℕ => contains x.1.1 x.1.2 x.2)
    (encProd (encProd inputEnc encUnary) encUnary) encBool := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) encUnary)
  exact listGetDWithInput (listGetDWithInput x.fst'.fst'.snd'.fst' x.snd' []) x.fst'.snd' false

theorem owner_time : ComputableInPolyTime (fun x : Input × ℕ => owner x.1 x.2)
    (encProd inputEnc encUnary) (encSilentOption encUnary) :=
  findWithInput (range.comp (b_time.comp (fst _ _))) contains_time

theorem port_time : ComputableInPolyTime (fun x : (Input × ℕ) × Bool => port x.1.1 x.1.2 x.2)
    (encProd (encProd inputEnc encUnary) encBool) encUnary := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) encBool)
  have ho := owner_time.comp x.fst'
  have j := optionGetDWithInput ho (const 0)
  have val := unary_add' (unary_add' (n_time.comp x.fst'.fst') (unary_mul' (const 2) j))
    (bool_toUnary.comp x.snd')
  apply ((optionIsSome ho).ite val x.fst'.snd').of_enc_eq
  intro q
  rcases q with ⟨⟨p,i⟩,s⟩
  cases h : owner p i <;> simp [port,h,Function.comp_def,Bool.toNat]

theorem oldEntry_time : ComputableInPolyTime (fun x : (Input × ℕ) × Pair => oldEntry x.1.1 x.1.2 x.2)
    (encProd (encProd inputEnc encUnary) pairEnc) entryEnc := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) pairEnc)
  let p := x.fst'.fst'
  let i := x.fst'.snd'
  have ends := (record_time.comp (p.fst'.fst'.prod i)).fst'
  have a := port_time.comp ((p.prod ends.fst').prod x.snd'.fst')
  have d := port_time.comp ((p.prod ends.snd').prod x.snd'.snd')
  have a0 := port_time.comp ((p.prod ends.fst').prod (const false))
  have d0 := port_time.comp ((p.prod ends.snd').prod (const false))
  have c := listGetDWithInput p.snd'.snd'.fst' i (0:ℚ)
  have z := listGetDWithInput p.snd'.snd'.snd' i (0:ℚ)
  have frac := (a0.decide_eq' d0).ite (const 0) (rat_mul' z (const (1/4:ℚ)))
  apply ((a.prod d).prod (c.prod frac)).of_enc_eq
  intro q
  simp [oldEntry,div_eq_mul_inv]

theorem crossing_time : ComputableInPolyTime (fun x : (Input × ℕ) × ℕ => crossing x.1.1 x.1.2 x.2)
    (encProd (encProd inputEnc encUnary) encUnary) encBool := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) encUnary)
  let p := x.fst'.fst'
  let j := x.fst'.snd'
  have ends := (record_time.comp (p.fst'.fst'.prod x.snd')).fst'
  have a := contains_time.comp ((p.prod ends.fst').prod j)
  have d := contains_time.comp ((p.prod ends.snd').prod j)
  exact bool_not.comp (a.decide_eq' d)

theorem cutMass_time : ComputableInPolyTime (fun p : Input × ℕ => cutMass p.1 p.2)
    (encProd inputEnc encUnary) encRat := by
  let y := id' (encIn := encProd (encProd inputEnc encUnary) encUnary)
  exact rat_sum.comp (listTabulate (m_time.comp (fst _ _))
    (crossing_time.ite (listGetDWithInput y.fst'.fst'.snd'.snd'.snd' y.snd' (0:ℚ)) (const 0)))

theorem pairEntry_time : ComputableInPolyTime (fun p : Input × ℕ => pairEntry p.1 p.2)
    (encProd inputEnc encUnary) entryEnc := by
  let y := id' (encIn := encProd inputEnc encUnary)
  have a := unary_add' (n_time.comp y.fst') (unary_mul' (const 2) y.snd')
  have d := unary_add' a (const 1)
  have z := rat_sub' (const 1) (rat_mul' cutMass_time (const (1/2:ℚ)))
  apply ((a.prod d).prod ((const (encOut := encRat) 0).prod z)).of_enc_eq
  intro p
  simp [pairEntry,div_eq_mul_inv]

theorem entries_time : ComputableInPolyTime entries inputEnc (encList entryEnc) := by
  let i := id' (encIn := inputEnc)
  have inner : ComputableInPolyTime (fun x : Input × ℕ => pairPorts.map (oldEntry x.1 x.2))
      (encProd inputEnc encUnary) (encList entryEnc) :=
    mapConst pairPorts (fun ab _ => oldEntry_time.comp (id'.prod (const ab)))
  have old := flatMapWithInput (f := fun p i => pairPorts.map (oldEntry p i)) (range.comp m_time) inner
  have new := mapWithInput (range.comp b_time) pairEntry_time
  exact (listAppend entryEnc).comp (old.prod new)

theorem terminals_time : ComputableInPolyTime terminals inputEnc maskEnc := by
  let x := id' (encIn := inputEnc)
  have many := listTabulate (g := fun (_ : Input) (_ : ℕ) => true) (unary_mul' (const 2) b_time) (const (encOut := encBool) true)
  apply ((listAppend encBool).comp (x.fst'.snd'.prod many)).of_enc_eq
  intro p
  simp [terminals,List.map_const']

theorem toll_time : ComputableInPolyTime toll inputEnc encRat := by
  exact rat_add' (rat_sum.comp ((map (rat_mul.comp (snd _ _))).comp entries_time)) (const 1)

theorem marked_time : ComputableInPolyTime (fun x : Input × Entry => marked x.1 x.2)
    (encProd inputEnc entryEnc) encRat := by
  let x := id' (encIn := encProd inputEnc entryEnc)
  have a := x.snd'.fst'.fst'
  have d := x.snd'.fst'.snd'
  have nn := n_time.comp x.fst'
  have t := toll_time.comp x.fst'
  have ca := (unary_le' nn a).ite t (const 0)
  have cd := (unary_le' nn d).ite t (const 0)
  exact (rat_add' x.snd'.snd'.fst' ((a.decide_eq' d).ite (const 0) (rat_add' ca cd))).of_enc_eq fun q => by simp [marked,Function.comp_def]

theorem compile_time : ComputableInPolyTime compile inputEnc RuntimeJoinInput.inputEnc := by
  have n' := unary_add' n_time (unary_mul' (const 2) b_time)
  have es := (map ((fst _ _).prod (const (encOut := encNat) 0))).comp entries_time
  have c := mapWithInput entries_time marked_time
  have z := (map ((snd _ _).snd')).comp entries_time
  exact ((n'.prod es).prod terminals_time).prod (c.prod z)

theorem solve_time (K : KBound) : ComputableInPolyTime (solve K) inputEnc maskEnc :=
  (RuntimeJoinInput.join_time K).comp compile_time

#print axioms solve_time
end PCTSP.RuntimeCompactTape
