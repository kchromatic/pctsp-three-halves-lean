module

public import PCTSP.RuntimePruneV8
public import PCTSP.RuntimeOddCutAdapterV8
public import PCTSP.ActiveJoinV8

@[expose] public section

namespace PCTSP.RuntimePrune
open Finset WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeOddCut
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (T : Finset V) (ht : Even T.card)
    (v : V ≃ Fin n) (k : E ≃ Fin m)

abbrev net := encode (asWTAP g T ht) (fun _ => 0) v k
abbrev static : RuntimeWalk.Static := (net g T ht v k,mask v T)

omit [Fintype V] [Fintype E] in
theorem erase_mask (H : Finset E) (e : E) :
    erase (mask k H) (k e).val = mask k (H.erase e) := by
  unfold erase
  simp only [mask,List.length_ofFn]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  simp [i.isLt,Finset.mem_erase,← Fin.ext_iff]
  have he : i = k e ↔ k.symm i = e := by
    constructor
    · intro h; rw [h,k.symm_apply_apply]
    · intro h; rw [← h,k.apply_symm_apply]
  by_cases h : i = k e
  · simp [h]
  · simp [h,show k.symm i ≠ e from fun hh => h (he.mpr hh)]

omit [Fintype V] [Fintype E] in
theorem point_mask (H : Finset E) :
    point (mask k H) = (pack g T ht v k (ActiveJoin.maskPoint H)).2 := by
  simp [point,mask,pack,ActiveJoin.maskPoint,List.map_ofFn,Function.comp_def]

theorem test_mask (H : Finset E) :
    (separate (static g T ht v k,point (mask k H))).isNone =
      ActiveJoin.coverTest (sep g T ht v k) H := by
  rw [point_mask g T ht v k H]
  change (separate (pack g T ht v k (ActiveJoin.maskPoint H))).isNone = _
  rcases separate_spec g T ht v k (ActiveJoin.maskPoint H) with
    ⟨h,hb,hc⟩ | ⟨e,h,he⟩ | ⟨e,h,he⟩ | ⟨S,h,ho,hc⟩
  · simp [ActiveJoin.coverTest,sep,h]
  · simp [ActiveJoin.coverTest,sep,h,decode]
  · simp [ActiveJoin.coverTest,sep,h,decode]
  · simp [ActiveJoin.coverTest,sep,h,decode,ho]

theorem step_mask (H : Finset E) (e : E) :
    step (static g T ht v k) (mask k H) (k e).val =
      mask k (if ActiveJoin.coverTest (sep g T ht v k) (H.erase e) then H.erase e else H) := by
  simp only [step,erase_mask,test_mask]
  split <;> rfl

theorem fold_mask (xs : List E) (H : Finset E) :
    (xs.map (fun e => (k e).val)).foldl (step (static g T ht v k)) (mask k H) =
      mask k (JoinPrune.scan (ActiveJoin.coverTest (sep g T ht v k)) xs H).1 := by
  induction xs generalizing H with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.foldl_cons,step_mask,JoinPrune.scan]
    exact ih _

def order := List.ofFn k.symm

omit [Fintype E] [DecidableEq E] in
theorem order_range : (order k).map (fun e => (k e).val) = List.range m := by
  apply Eq.symm
  simpa [order,List.map_ofFn,Function.comp_def] using
    (WTAP.Frontier.Codec.tabulate (n := m) (f := fun i : ℕ => i) (g := fun i : Fin m => i.val) (by intro i; rfl))

theorem prune_mask (H : Finset E) :
    prune (static g T ht v k,mask k H) =
      mask k (JoinPrune.scan (ActiveJoin.coverTest (sep g T ht v k)) (order k) H).1 := by
  unfold prune
  rw [encode_length,← order_range k]
  exact fold_mask g T ht v k _ H

#print axioms prune_mask
end PCTSP.RuntimePrune
