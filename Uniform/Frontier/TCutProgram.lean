module

public import Uniform.Frontier.FlowSimulation

@[expose] public section

/-!
A stack machine for minimum T-cuts. A frame stores a two-bit instruction,
the current terminal mask, and an optional first answer. A query expands
to a smaller query and a continuation. A fork runs the second child after
the first one has returned. Each continuation recomputes the same pair cut.
-/
namespace WTAP.Frontier.ParityCut
open Turing.MultiTapeTM Flow

abbrev Mask := List Bool
abbrev Frame := (Bool × Bool) × Mask × Mask
abbrev State := List Frame × Mask
abbrev frameEnc := encProd (encProd encBool encBool) (encProd maskEnc maskEnc)
abbrev stackEnc := encList frameEnc
abbrev stateEnc := encProd stackEnc maskEnc
abbrev inputEnc := encProd netEnc maskEnc

def fit (n : ℕ) (A : Mask) := (List.range n).map fun i => A.getD i false
def inside (n : ℕ) (T A : Mask) := (List.range n).map fun i => T.getD i false && A.getD i false
def opposite (A : Mask) := A.map Bool.not
def erase (n : ℕ) (T : Mask) (s : ℕ) :=
  (List.range n).map fun i => !(decide (i = s)) && T.getD i false

def project (n : ℕ) (A : Mask) (s : ℕ) (X : Mask) :=
  inside n A (if X.getD s false then opposite X else X)

def terminals (T : Mask) := (List.range T.length).filter fun i => T.getD i false
def count (T : Mask) := (terminals T).length
def first (T : Mask) := (terminals T).getD 0 0
def second (T : Mask) := (terminals T).getD 1 0

def capacity (g : Net) (X : Mask) := (g.2.map fun a =>
  if X.getD a.1.1 false = X.getD a.1.2 false then 0 else a.2).sum

def pair (g : Net) (T : Mask) := fit g.1 (cut (g,first T,second T))
def remove (n : ℕ) (T : Mask) := erase n (erase n T (first T)) (second T)
def pick (g : Net) (X Y : Mask) :=
  if decide (capacity g X ≤ capacity g Y) then X else Y
def improve (g : Net) (A D X : Mask) :=
  if decide (0 < count D) && decide (capacity g X < capacity g A) then X else A

def call (T : Mask) : Frame := ((false,false),T,[])
def finish (T : Mask) : Frame := ((false,true),T,[])
def fork (T : Mask) : Frame := ((true,false),T,[])
def merge (T X : Mask) : Frame := ((true,true),T,X)

def action (g : Net) (f : Frame) (Y : Mask) : State :=
  let n := g.1
  let T := fit n f.2.1
  let A := pair g T
  let D := remove n T
  let L := inside n T A
  if f.1.1 then
    if f.1.2 then
      ([],pick g (project n A (second T) f.2.2) (project n (opposite A) (first T) Y))
    else ([call (inside n T (opposite A)),merge T (fit n Y)],[])
  else
    if f.1.2 then ([],improve g A D (fit n Y))
    else if decide (count T = 0) then ([],fit n [])
    else if (count L).testBit 0 then ([call D,finish T],[])
    else ([call L,fork T],[])

def tick (g : Net) (z : State) : State :=
  if decide (z.1.length = 0) then z else
    let a := action g (z.1.getD 0 (call [])) z.2
    (a.1 ++ z.1.drop 1, a.2)

def minimum (q : Net × Mask) : Mask :=
  ((tick q.1)^[4*q.1.1 + 1] ([call q.2],[])).2

end WTAP.Frontier.ParityCut
