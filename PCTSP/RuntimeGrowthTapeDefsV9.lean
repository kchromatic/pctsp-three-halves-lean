module

public import PCTSP.RuntimeGraphOpsV9
public import PCTSP.RuntimeGrowthV8
public import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-! Native sparse tape implementation of ordered dual growth.
The rows are chronological region records, with a bit recording membership
in the current partition. The merger log records oriented children. -/
namespace PCTSP.RuntimeGrowthTape
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open PCTSP.RuntimeGraphOps
set_option maxHeartbeats 500000

abbrev Input := ((Net × Mask) × Bool) × (List ℚ × List ℚ)
abbrev inputEnc := encProd (encProd (encProd netEnc maskEnc) encBool)
  (encProd (encList encRat) (encList encRat))
abbrev Row := (Mask × Bool) × (ℚ × (ℚ × List ℚ))
abbrev rowEnc := encProd (encProd maskEnc encBool) (encProd encRat (encProd encRat (encList encRat)))
abbrev Merge := (Mask × Mask) × ℕ
abbrev mergeEnc := encProd (encProd maskEnc maskEnc) encUnary
abbrev State := (List Row × List Merge) × Bool
abbrev stateEnc := encProd (encProd (encList rowEnc) (encList mergeEnc)) encBool
abbrev Current := Input × State
abbrev currentEnc := encProd inputEnc stateEnc
abbrev Event := (Bool × ℕ) × ℚ -- true = edge
abbrev eventEnc := encProd (encProd encBool encUnary) encRat

def n (p : Input) := p.1.1.1.1
def m (p : Input) := p.1.1.1.2.length
def rows (s : State) := s.1.1
def log (s : State) := s.1.2
def region (r : Row) := r.1.1
def live (r : Row) := r.1.2
def elapsed (r : Row) := r.2.1
def grow (r : Row) := r.2.2.1
def payment (r : Row) := r.2.2.2

def single (k i : ℕ) : Mask := (List.range k).map fun j => decide (i = j)
def cross (p : Input) (a : Mask) (i : ℕ) : Bool :=
  let e := (record p.1.1.1 i).1
  !(decide (a.getD e.1 false = a.getD e.2 false))

def zeroRow (p : Input) (a : Mask) : Row := ((a,true),(0,(0,List.replicate (n p) 0)))
def initial (p : Input) : State :=
  let vs := (List.range (n p)).filter fun i => !(p.1.1.2.getD i false)
  ((zeroRow p p.1.1.2 :: vs.map (fun i => zeroRow p (single (n p) i)),[]),false)

def spent (z : Current) (i : ℕ) : ℚ := ((rows z.2).map fun r => (payment r).getD i 0).sum
def load (z : Current) (i : ℕ) : ℚ := ((rows z.2).map fun r =>
  if cross z.1 (region r) i then grow r else 0).sum
def separated (z : Current) (i : ℕ) : Bool :=
  (rows z.2).any fun r => live r && cross z.1 (region r) i

def payer (z : Current) (r : Row) : Option ℕ :=
  (List.range (n z.1)).find? fun i => (region r).getD i false && decide (spent z i < z.1.2.2.getD i 0)
def debit (z : Current) (r : Row) : Bool :=
  live r && maskDisjoint (region r) z.1.1.1.2
def payChoice (z : Current) (r : Row) : Option ℕ :=
  if debit z r then payer z r else none
def active (z : Current) (r : Row) : Bool :=
  (payChoice z r).isSome || (live r && !maskDisjoint (region r) z.1.1.1.2 && z.1.1.2)
def payRate (z : Current) (i : ℕ) : ℚ := ((rows z.2).map fun r =>
  if payChoice z r = some i then 1 else 0).sum
def edgeRate (z : Current) (i : ℕ) : ℚ := ((rows z.2).map fun r =>
  if active z r && cross z.1 (region r) i then 1 else 0).sum
def edgeCandidate (z : Current) (i : ℕ) : List Event :=
  let c := z.1.2.1.getD i 0
  let l := load z i
  let d := edgeRate z i
  if separated z i && decide (l = c) then [((true,i),0)]
  else if 0 < d then [((true,i),(c-l)/d)] else []
def vertexCandidate (z : Current) (i : ℕ) : List Event :=
  let d := payRate z i
  if 0 < d then [((false,i),(z.1.2.2.getD i 0-spent z i)/d)] else []
def candidates (z : Current) : List Event :=
  (List.range (m z.1)).flatMap (edgeCandidate z) ++
  (List.range (n z.1)).flatMap (vertexCandidate z)
def choose (rs : List Event) : Option Event :=
  rs.find? fun a => !(rs.any fun b => decide (b.2 < a.2))

def advanceRow (z : Current) (t : ℚ) (r : Row) : Row :=
  (r.1,(elapsed r + (if live r then t else 0),
    (grow r + (if active z r then t else 0),
      (List.range (n z.1)).map fun i =>
        (payment r).getD i 0 + (if payChoice z r = some i then t else 0))))
def owner (z : Current) (i : ℕ) : Mask :=
  region (((rows z.2).find? fun r => live r && (region r).getD i false).getD (([],false),(0,(0,[]))))
def closeRow (a b : Mask) (r : Row) : Row :=
  ((region r,live r && !(decide (region r = a) || decide (region r = b))),r.2)
def merger (z : Current) (i : ℕ) : Merge :=
  let e := (record z.1.1.1.1 i).1
  ((owner z e.1, owner z e.2),i)
def mergeRows (p : Input) (rs : List Row) (h : Merge) : List Row :=
  rs.map (closeRow h.1.1 h.1.2) ++ [zeroRow p (maskOr h.1.1 h.1.2)]
def perform (z : Current) (a : Event) : State :=
  let rs := (rows z.2).map (advanceRow z a.2)
  if a.1.1 then
    let h := merger z a.1.2
    ((mergeRows z.1 rs h,log z.2 ++ [h]),false)
  else ((rs,log z.2),false)
def step (z : Current) : State :=
  if z.2.2 then z.2 else
  match choose (candidates z) with
  | none => (z.2.1,true)
  | some a => perform z a

/-- A polynomial size cap, independently computable on every raw input.
The initial state's length is included, so the guard applies even to
malformed inputs. -/
def cap (p : Input) : ℕ :=
  let k := (inputEnc p).length + 1
  100*k*k*k*k*k + (stateEnc (initial p)).length

def guardedStep (p : Input) (s : State) : State :=
  let t := step (p,s)
  if (stateEnc t).length ≤ cap p then t else s

def iterations (p : Input) : ℕ := 2*n p+1

def full (p : Input) : State := (guardedStep p)^[iterations p] (initial p)

end PCTSP.RuntimeGrowthTape
