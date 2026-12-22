module

public import PCTSP.RuntimeScanV9
public import PCTSP.RuntimeReachV9

@[expose] public section

namespace PCTSP.RuntimeCopies
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut RuntimeGraphOps
set_option maxHeartbeats 4000000

/-- A reached bit and the parity signature of a concrete rootward path.
Every row has fixed width m, and every layer exactly n rows. -/
abbrev Row := Bool × Mask
abbrev rowEnc := encProd encBool maskEnc
abbrev Table := List Row
abbrev tableEnc := encList rowEnc
abbrev Params := Net × Mask
abbrev paramsEnc := encProd netEnc maskEnc
abbrev Input := Params × Mask
abbrev inputEnc := encProd paramsEnc maskEnc
abbrev Layer := Params × Table
abbrev layerEnc := encProd paramsEnc tableEnc
abbrev Query := Layer × ℕ
abbrev queryEnc := encProd layerEnc encUnary

def get (tab : Table) (i : ℕ) : Row := tab.getD i (false,[])

def next (g : Net) (v e : ℕ) : ℕ :=
  let ab := (record g e).1
  if ab.1 = v then ab.2 else ab.1

def usable (q : Query) (e : ℕ) : Bool :=
  let g := q.1.1.1
  let ab := (record g e).1
  q.1.1.2.getD e false && (decide (ab.1 = q.2) || decide (ab.2 = q.2)) &&
    (get q.1.2 (next g q.2 e)).1

def probe (q : Query) : Option ℕ := (List.range q.1.1.1.2.length).find? (usable q)

def extend (q : Query) : Row :=
  let g := q.1.1.1
  let old := get q.1.2 q.2
  if old.1 then (true,fit g.2.length old.2) else
  match probe q with
  | none => (false,emptyMask g.2.length)
  | some e => (true,maskXor (fit g.2.length (get q.1.2 (next g q.2 e)).2) (singletonMask g.2.length e))

def advance (p : Params) (tab : Table) : Table := (List.range p.1.1).map (fun i => extend ((p,tab),i))
def initial (p : Input) : Table := (List.range p.1.1.1).map fun i => (p.2.getD i false,emptyMask p.1.1.2.length)
def table (p : Input) : Table := (advance p.1)^[p.1.1.1] (initial p)

/-- Select the parity signature of the rootward route at i iff i is a terminal. -/
def pick (m : ℕ) (T : Mask) (tab : Table) (i : ℕ) : Mask :=
  if T.getD i false then fit m (get tab i).2 else emptyMask m

def combine (g : Net) (T : Mask) (tab : Table) : Mask :=
  (List.range g.1).foldl (fun s i => maskXor s (pick g.2.length T tab i)) (emptyMask g.2.length)

def copies (p : Input × Mask) : Mask := combine p.1.1.1 p.2 (table p.1)

end PCTSP.RuntimeCopies
