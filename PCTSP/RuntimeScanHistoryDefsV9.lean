module

public import PCTSP.RuntimeScanBridgeV9

@[expose] public section

/-! Correctness of backward replay of a chronological merger history. -/
namespace PCTSP.RuntimeScan
open Finset Model Scan Growth
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (g : Graph V E) (Q : Finset V)

inductive MergeHistory : List (TypedMerge V E) → Forest g Q → Prop
  | initial (f : Forest g Q) (hD : f.D = ∅)
      (base : ∀ A ∈ f.P, A ⊆ Q ∨ A.card ≤ 1) : MergeHistory [] f
  | snoc {ls : List (TypedMerge V E)} {f f' : Forest g Q} (h : MergeHistory ls f)
      (A B : Finset V) (e : E)
      (hA : A ∈ f.P) (hB : B ∈ f.P) (hne : A ≠ B)
      (ha : g.a e ∈ A) (hb : g.b e ∈ B)
      (hP : f'.P = insert (A ∪ B) ((f.P.erase A).erase B))
      (hF : f'.fam = insert (A ∪ B) f.fam)
      (hD : insert e f.D ⊆ f'.D) :
      MergeHistory (ls ++ [((A,B),e)]) f'

end PCTSP.RuntimeScan
