module

public import Uniform.Frontier.HomPruneMath
public import Uniform.Frontier.PruneTime

@[expose] public section


/-!
Support deletion for normalized nonnegative kernel vectors. The rows
added to each query force exactly the discarded variables to zero.
Only a bit mask and a cursor survive from one query to the next.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

def pruneQuery (z : Data) (mask : Tape) : Data :=
  (z.1,z.2 ++ (Prune.diagonal z.1 mask).map fun t => t.map fun b => if b then 1 else 0)

def pruneStep (oracle : Data → Bool) (z : Data) (s : ℕ × Tape) :=
  let trial := s.2.set s.1 true
  (s.1 + 1, if oracle (pruneQuery z trial) then trial else s.2)

def prune (oracle : Data → Bool) (z : Data) :=
  pruneQuery z (((pruneStep oracle z)^[z.1] (0,List.replicate z.1 false)).2)

theorem pruneQuery_time :
    ComputableInPolyTime (fun z : Data × Tape => pruneQuery z.1 z.2)
      (encProd dataEnc keyEnc) dataEnc := by
  have x := fst dataEnc keyEnc
  have bit : ComputableInPolyTime (fun b : Bool => if b then (1:ℤ) else 0) encBool encIntBin :=
    (id' (encIn := encBool)).ite (const 1) (const 0)
  have diag := (map (map bit)).comp (Prune.diagonal_time.comp (x.fst'.prod (snd _ _)))
  exact x.fst'.prod ((listAppend (encList encIntBin)).comp (x.snd'.prod diag))

variable {oracle : Data → Bool}

theorem pruneStep_time (ht : ComputableInPolyTime oracle dataEnc encBool) :
    ComputableInPolyTime (fun q : Data × (ℕ × Tape) => pruneStep oracle q.1 q.2)
      (encProd dataEnc Prune.stateEnc) Prune.stateEnc := by
  have s := snd dataEnc Prune.stateEnc
  have trial := listSetWithInput encBool s.snd' s.fst' (const true)
  have ok := ht.comp (pruneQuery_time.comp ((fst _ _).prod trial))
  exact (unary_succ.comp s.fst').prod (ok.ite trial s.snd')

theorem pruneStep_growth (z : Data) (s : ℕ × Tape) :
    (Prune.stateEnc (pruneStep oracle z s)).length ≤ (Prune.stateEnc s).length + 2 := by
  have h (xs : Tape) : (keyEnc xs).length = 3 * xs.length := by
    induction xs with
    | nil => simp [keyEnc]
    | cons b bs ih =>
      rw [keyEnc,length_encList,List.map_cons,List.sum_cons,← length_encList]
      change 2 * [b].length + 1 + (keyEnc bs).length = _
      rw [ih,List.length_cons]
      simp
      omega
  simp only [Prune.stateEnc,length_encProd,encUnary_apply,List.length_replicate,h,pruneStep]
  split
  · rw [List.length_set]; omega
  · omega

theorem prune_time (ht : ComputableInPolyTime oracle dataEnc encBool) :
    ComputableInPolyTime (prune oracle) dataEnc dataEnc := by
  have z := id' (encIn := dataEnc)
  have init : ComputableInPolyTime (fun x : Data => (0,List.replicate x.1 false))
      dataEnc Prune.stateEnc := (const 0).prod (replicate z.fst' (const false))
  have loop := iterateWith_of_bounded_growth (step := pruneStep oracle) z z.fst' init
    (pruneStep_time ht) (.const 2) pruneStep_growth
  exact pruneQuery_time.comp (z.prod loop.snd')

#print axioms prune_time
end WTAP.Frontier.Hom
