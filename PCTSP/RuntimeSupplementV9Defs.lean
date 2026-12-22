module

public import PCTSP.RuntimeCopiesV9Defs
public import PCTSP.RuntimeThresholdV9

@[expose] public section

namespace PCTSP.RuntimeSupplement
open WTAP.Frontier.Flow WTAP.Frontier.ParityCut Turing.MultiTapeTM ComputableInPolyTime RuntimeGraphOps
set_option maxHeartbeats 1500000

/-- Net and history; first pruned vertices, tree and odd vertices; LP y. -/
abbrev Input := RuntimeScan.Params × ((Mask × Mask × Mask) × List ℚ)
abbrev inputEnc := encProd RuntimeScan.paramsEnc (encProd (encProd maskEnc (encProd maskEnc maskEnc)) ratListEnc)

def marks (p : Input) (t : ℚ) : Mask :=
  (List.range p.2.1.1.length).map fun i => p.2.1.1.getD i false && decide (t ≤ p.2.2.getD i 0)

def pick (p : Input) (t : ℚ) : Mask :=
  let R := marks p t
  let F := maskAnd p.2.1.2.1 (RuntimeScan.scan (p.1,R)).2.1
  RuntimeCopies.copies (((p.1.1,F),R),p.2.1.2.2)

def piece (p : Input) (e : ℕ) (tw : ℚ × ℚ) : ℚ :=
  if (pick p tw.1).getD e false then tw.2 else 0

def value (p : Input) (e : ℕ) : ℚ := ((RuntimeInputV9.thresholdPairs p.2.2).map (piece p e)).sum

def supplement (p : Input) : List ℚ := (List.range p.1.1.2.length).map (value p)

end PCTSP.RuntimeSupplement
