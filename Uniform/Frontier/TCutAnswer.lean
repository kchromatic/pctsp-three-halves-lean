module

public import Uniform.Frontier.TCutProof
public meta import Uniform.Frontier.TCutProgram
public meta import Uniform.Frontier.TCutProof

@[expose] public section

/-!
Expose the binary minimum capacity alongside the bit mask of its shore.
A separation procedure can compare the first field with its threshold
and use the second to recover a violated row.
-/
namespace WTAP.Frontier.ParityCut
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Local.Separation Flow

def answer (q : Net × Mask) : ℕ × Mask :=
  let X := minimum q
  (capacity q.1 X,X)

theorem answer_time : ComputableInPolyTime answer inputEnc (encProd encNat maskEnc) :=
  (capacity_time (fst netEnc maskEnc) minimum_time).prod minimum_time

theorem answer_spec {V K : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype K]
    [DecidableEq K] (G : Graph V K) (w : K → ℕ) (v : V ≃ Fin n) (k : K ≃ Fin m)
    (hex : ∃ U, G.tCut U) :
    ∃ U, G.IntMinimum w U ∧
      answer (encode G w v k,Flow.mask v G.terminals) = (G.intCapacity w U,Flow.mask v U) := by
  obtain ⟨U,hu,h⟩ := minimum_spec G w v k hex
  refine ⟨U,hu,?_⟩
  simp only [answer,h,capacity_mask,WTAP.Time.TCut.value_eq]

-- The first examples from Time.TCutTest exercise deletion and a fork.
-- In the second, the unit-capacity pair cut has even terminal parity.
#guard (answer ((4,[((0,1),5),((1,2),3),((2,3),7)]),List.replicate 4 true)).1 == 5
#guard (answer ((4,[((0,2),7),((2,1),1),((1,3),4)]),List.replicate 4 true)).1 == 4

-- Separate labels for parallel edges, and no contribution from a loop.
#guard (answer ((2,[((0,1),5),((1,0),12),((1,1),25)]),[true,true])).1 == 17
#guard (answer ((2,[]),[true,true])).1 == 0

#print axioms answer_time
#print axioms answer_spec
end WTAP.Frontier.ParityCut
