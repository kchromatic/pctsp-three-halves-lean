module

public import PCTSP.RuntimeScanV9
public import PCTSP.RuntimeRootPruneSpecV9
public import PCTSP.RuntimeGraphOpsSpecV9

@[expose] public section

namespace PCTSP.RuntimeRootPrune
open WTAP.Frontier.Flow RuntimeGraphOps Finset Scan
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m) (R : Finset V)

def packParams (ls : List (Finset V)) : Params := ((netPack g v k,mask v R),ls.map (mask v))
def packState (s : TypedState V E) : State := (mask v s.1,mask k s.2)

omit [Fintype V] in
theorem bad_spec (ls : List (Finset V)) (s : TypedState V E) (S : Finset V) :
    bad (packParams g v k R ls,packState v k s) (mask v S) = typedBad g R s S := by
  simp only [bad,packParams,packState,maskDisjoint_mask,cutMask_mask,maskAnd_mask,maskCount_mask,typedBad]
  by_cases ha : Disjoint S R <;> by_cases hb : Disjoint S s.1 <;> by_cases hc : (s.2 ∩ g.cut S).card ≤ 1 <;> simp [ha,hb,hc]

omit [Fintype V] in
theorem findBad_spec (ls : List (Finset V)) (s : TypedState V E) :
    findBad (packParams g v k R ls,packState v k s) = (ls.find? (typedBad g R s)).map (mask v) := by
  unfold findBad
  have h : ∀ S, bad (packParams g v k R ls,packState v k s) (mask v S) = typedBad g R s S :=
    bad_spec g v k R ls s
  change (ls.map (mask v)).find? (bad (packParams g v k R ls,packState v k s)) = _
  rw [List.find?_map]
  exact congrArg (fun q => (ls.find? q).map (mask v)) (funext h)

omit [Fintype V] in
private theorem keep_inter (D : Finset E) (S : Finset V) : D ∩ outside g S = keep g D S := by
  ext e
  simp [outside,keep]

omit [Fintype V] in
theorem remove_spec (ls : List (Finset V)) (s : TypedState V E) (S : Finset V) :
    remove (packParams g v k R ls,packState v k s) (mask v S) = packState v k (s.1 \ S,keep g s.2 S) := by
  simp [remove,packParams,packState,maskDiff_mask,outsideMask_mask,maskAnd_mask,keep_inter]

omit [Fintype V] in
theorem step_spec (ls : List (Finset V)) (s : TypedState V E) :
    step (packParams g v k R ls) (packState v k s) = packState v k (typedStep g R ls s) := by
  unfold step typedStep
  rw [findBad_spec]
  cases h : ls.find? (typedBad g R s) with
  | none => rfl
  | some S => exact remove_spec g v k R ls s S

omit [Fintype V] in
theorem iterate_spec (ls : List (Finset V)) (s : TypedState V E) (fuel : ℕ) :
    (step (packParams g v k R ls))^[fuel] (packState v k s) = packState v k (finish g R ls fuel s) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply',ih]
    change step _ (packState v k ((typedStep g R ls)^[fuel] s)) = packState v k ((typedStep g R ls)^[fuel+1] s)
    rw [Function.iterate_succ_apply']
    exact step_spec g v k R ls _

omit [Fintype V] in
theorem prune_spec (ls : List (Finset V)) (s : TypedState V E) :
    prune (packParams g v k R ls,packState v k s) = packState v k (finish g R ls n s) := by
  unfold prune
  exact iterate_spec g v k R ls s n

/-- The mask algorithm, not just an existential polynomially sized output,
satisfies the full pruning theorem. -/
theorem prune_valid (ls : List (Finset V)) (frozen : Finset V → Prop)
    (covers : ∀ S, S ∈ ls ↔ frozen S) {W : Finset V} {D : Finset E}
    (hR : R ⊆ W) (h : Rooted g W R D) :
    ∃ K B, prune (packParams g v k R ls,packState v k (W,D)) = (mask v K,mask k B) ∧
      Pruned g W R D frozen K B := by
  let o := finish g R ls n (W,D)
  have hn : W.card ≤ n := by
    have hh := Fintype.card_congr v
    simp at hh
    exact (card_le_univ _).trans hh.le
  refine ⟨o.1,o.2,prune_spec g v k R ls _,finish_spec g R ls frozen covers n hn hR h⟩

#print axioms prune_valid
end PCTSP.RuntimeRootPrune
