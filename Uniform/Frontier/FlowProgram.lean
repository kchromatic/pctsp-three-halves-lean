module

public import Uniform.Frontier.FlowSpec
public import Uniform.Frontier.DecisionBudget
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

@[expose] public section

/-!
Capacity scaling for an explicitly encoded undirected multigraph.
An edge is an endpoint pair and a binary capacity. The index of the
record identifies the edge, including parallel edges. Vertex indices,
the number of vertices, and edge indices are in unary.
-/
namespace WTAP.Frontier.Flow
open Turing.MultiTapeTM

abbrev Edge := (ℕ × ℕ) × ℕ
abbrev Net := ℕ × List Edge
abbrev Query := Net × ℕ × ℕ
abbrev Arc := ℕ × Bool
abbrev Packet := ℕ × List Arc
abbrev Ledger := List Packet
abbrev Search := Query × ℕ × Ledger

abbrev edgeEnc := encProd (encProd encUnary encUnary) encNat
abbrev netEnc := encProd encUnary (encList edgeEnc)
abbrev queryEnc := encProd netEnc (encProd encUnary encUnary)
abbrev arcEnc := encProd encUnary encBool
abbrev pathEnc := encList arcEnc
abbrev packetEnc := encProd encNat pathEnc
abbrev ledgerEnc := encList packetEnc
abbrev searchEnc := encProd queryEnc (encProd encNat ledgerEnc)
abbrev maskEnc := encList encBool

def record (g : Net) (i : ℕ) := g.2.getD i ((0,0),0)
def endpoint (g : Net) (a : Arc) :=
  if a.2 then (record g a.1).1.2 else (record g a.1).1.1
def arcs (g : Net) := WTAP.Time.TCut.Flow.arcs (List.range g.2.length)

def enters (z : Search) (A : List Bool) (x : ℕ) (a : Arc) : Bool :=
  let g := z.1.1
  A.getD (endpoint g a) false &&
    decide (endpoint g (a.1,!a.2) = x) &&
    decide (WTAP.Time.TCut.Flow.can (fun i => (record g i).2)
      (WTAP.Time.TCut.Flow.read z.2.2) z.2.1 a)

def pred? (z : Search) (A : List Bool) (x : ℕ) := (arcs z.1.1).find? (enters z A x)

def expand (z : Search) (A : List Bool) :=
  (List.range z.1.1.1).map fun x => A.getD x false || (pred? z A x).isSome

def reach (z : Search) (r : ℕ) :=
  (expand z)^[r] ((List.range z.1.1.1).map fun x => decide (x = z.1.2.1))

/-- The head of the partial path gives the current vertex, so the state
needs only one additional arc per layer. -/
def cursor (q : Query) (p : List Arc) := p.head?.elim q.2.2 (endpoint q.1)

def back (z : Search) (p : List Arc) (r : ℕ) :=
  let x := cursor z.1 p
  let A := reach z r
  if A.getD x false then p else (pred? z A x).elim p (fun a => a :: p)

def route (z : Search) :=
  ((List.range z.1.1.1).reverse.foldl (back z) []).reverse

def shore (z : Search) := reach z z.1.1.1

def send (q : Query) (F : Ledger) (d : ℕ) :=
  let z : Search := (q,d,F)
  if (shore z).getD q.2.2 false then (d,route z) :: F else F

def width (g : Net) := ((g.2.map Prod.snd).foldl max 0).size

def scales (m b : ℕ) :=
  (List.range (b+1)).reverse.flatMap fun i => List.replicate (2*m) (2^i : ℕ)

def result (q : Query) := (scales q.1.2.length (width q.1)).foldl (send q) []

def cut (q : Query) : List Bool := shore (q,1,result q)

end WTAP.Frontier.Flow
