module

public import PCTSP.RuntimeRestoreSpecV9

@[expose] public section

/-! Composition of native restoration with the native odd-cut deletion
routine. Odd-cut pruning is used instead of the earlier path-toggle
implementation, with the same mathematical minimal-join contract. -/
namespace PCTSP.RuntimeRestore
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps

abbrev restorePruneInputEnc := encProd restoreInputEnc maskEnc

def restorePrune (p : RestoreInput × Mask) : Mask :=
  RuntimePrune.prune ((p.1.1.1,p.2),restore p.1)

theorem restorePrune_time : ComputableInPolyTime restorePrune restorePruneInputEnc maskEnc := by
  have p := fst restoreInputEnc maskEnc
  have t := snd restoreInputEnc maskEnc
  exact RuntimePrune.prune_time.comp ((p.fst'.fst'.prod t).prod (restore_time.comp p))

section Bridge
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (T : Finset V) (ht : Even T.card)
variable (v : V ≃ Fin n) (k : E ≃ Fin m)

omit [Fintype V] in
theorem join_covers {H : Finset E} (h : Join g T H) : EJ.Covers g T H := by
  intro S hs
  have hh := h S
  rw [oddCut,Nat.odd_iff] at hs
  exact card_pos.mp (by omega)

include ht

theorem rawPrune_spec (H : Finset E) (hH : Join g T H) :
    ∃ J ⊆ H, RuntimePrune.prune ((netPack g v k,mask v T),mask k H) = mask k J ∧
      Join g T J ∧ Minimal g T J := by
  let test := ActiveJoin.coverTest (RuntimeOddCut.sep g T ht v k)
  let es := RuntimePrune.order k
  let J := (JoinPrune.scan test es H).1
  have hall (e : E) : e ∈ es := by
    simp [es,RuntimePrune.order,List.mem_ofFn]
    exact ⟨k e,by simp⟩
  have hcov := join_covers g T hH
  obtain ⟨hsub,hc,_,hw⟩ := JoinPrune.scan_spec
    (ActiveJoin.cover_exact (RuntimeOddCut.sep_spec g T ht v k)) es H hcov
  have hW : ∀ e ∈ J, ∃ S, oddCut T S ∧ J ∩ g.cut S = {e} :=
    fun e h => hw e h (hall e)
  have hj : Join g T J := EJ.join_of_witnesses hc hW
  refine ⟨J,hsub,?_,hj,?_⟩
  · rw [netPack_encode g v k T ht]
    exact RuntimePrune.prune_mask g T ht v k H
  · intro I hi hI
    refine Subset.antisymm hi ?_
    intro e he
    obtain ⟨S,hs,hsole⟩ := hW e he
    obtain ⟨f,hf⟩ := join_covers g T hI S hs
    have hh : f ∈ J ∩ g.cut S := mem_inter.mpr ⟨hi (mem_inter.mp hf).1,(mem_inter.mp hf).2⟩
    rw [hsole,mem_singleton] at hh
    exact hh ▸ (mem_inter.mp hf).1

variable (vs : List V) (es : List E) (hv : ∀ u, u ∈ vs) (he : ∀ e, e ∈ es)
include hv he

/-- At the restoration interface, if the typed restoration theorem proves
that the lifted set is a join, the raw composed routine returns exactly
a subset of it which is a minimal join. -/
theorem restorePrune_spec (D x : Finset E) (xs : List (Finset V))
    (hjoin : Join g T (ExecutableRestoreV8.scan g D vs es xs x)) :
    ∃ J ⊆ ExecutableRestoreV8.scan g D vs es xs x,
      restorePrune (((netPack g v k,mask k D),(xs.map (mask v),mask k x)),mask v T) = mask k J ∧
      Join g T J ∧ Minimal g T J := by
  unfold restorePrune
  dsimp only
  rw [restore_mask g v k vs es hv he]
  exact rawPrune_spec g T ht v k _ hjoin

end Bridge
#print axioms restorePrune_time
#print axioms restorePrune_spec
end PCTSP.RuntimeRestore
