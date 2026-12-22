module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeCopiesV9Defs
public import PCTSP.RuntimeGraphOpsSpecV9
public import PCTSP.RuntimeCopiesParityV9

@[expose] public section

namespace PCTSP.RuntimeCopies
open Finset WTAP.Frontier.Flow RuntimeGraphOps
open ExecutableSupplementV7 (Route lookup routes routes_sound routes_complete)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)

def encodeRoute (p : Option (Route V E)) : Row :=
  match p with
  | none => (false,mask k ∅)
  | some p => (true,mask k (signature p.2))

def vs := List.ofFn v.symm
def es := List.ofFn k.symm

theorem vs_complete (w : V) : w ∈ vs v := List.mem_ofFn.mpr (v.symm.surjective w)
theorem es_complete (e : E) : e ∈ es k := List.mem_ofFn.mpr (k.symm.surjective e)
theorem vs_nodup : (vs v).Nodup := List.nodup_ofFn_ofInjective v.symm.injective

def packTable (f : V → Option (Route V E)) : Table := List.ofFn fun i => encodeRoute k (f (v.symm i))

theorem get_pack (f : V → Option (Route V E)) (w : V) :
  get (packTable v k f) (v w).val = encodeRoute k (f w) := by simp [get,packTable]

theorem fit_mask (S : Finset E) : WTAP.Frontier.ParityCut.fit m (mask k S) = mask k S := by
  unfold WTAP.Frontier.ParityCut.fit
  apply List.ext_getElem
  · simp [mask]
  · intro i hi hj
    simp [List.getElem_map, List.getElem_range, List.getD_eq_getElem, List.getElem?_eq_getElem hj]

theorem route_found (p : Option (Route V E)) : (encodeRoute k p).1 = p.isSome := by cases p <;> rfl

theorem next_spec (w : V) (e : E) :
    next (netPack g v k) (v w).val (k e).val = (v (if g.a e = w then g.b e else g.a e)).val := by
  unfold next; rw [netPack_record]; by_cases h : g.a e = w <;> simp [← Fin.ext_iff,h]

theorem usable_spec (F : Finset E) (f : V → Option (Route V E)) (w : V) (e : E) :
    usable (((netPack g v k,mask k F),packTable v k f),(v w).val) (k e).val =
      (ExecutableSupplementV7.probe g F f w e).isSome := by
  unfold usable
  dsimp only
  rw [netPack_record,mask_get,next_spec,get_pack,route_found]
  by_cases he : e ∈ F <;> by_cases ha : g.a e = w <;> by_cases hb : g.b e = w <;>
    simp [← Fin.ext_iff,he,ha,hb,ExecutableSupplementV7.probe]

private theorem index_list : (es k).map (fun e => (k e).val) = List.range m := by
  rw [es,List.map_ofFn]
  symm
  simpa only [List.map_id] using (WTAP.Frontier.Codec.tabulate (f := id) (g := (fun e => (k e).val) ∘ k.symm) (fun i => by simp))

private theorem find_spec (F : Finset E) (f : V → Option (Route V E)) (w : V) :
    probe (((netPack g v k,mask k F),packTable v k f),(v w).val) =
      ((es k).find? fun e => (ExecutableSupplementV7.probe g F f w e).isSome).map (fun e => (k e).val) := by
  unfold probe
  rw [netPack_length,← index_list k,List.find?_map]
  exact congrArg (fun q => ((es k).find? q).map (fun e => (k e).val)) (funext (usable_spec g v k F f w))

private theorem search_find (F : Finset E) (f : V → Option (Route V E)) (w : V) (ls : List E) :
    ExecutableSupplementV7.search g F f w ls =
      (ls.find? fun e => (ExecutableSupplementV7.probe g F f w e).isSome).bind (ExecutableSupplementV7.probe g F f w) := by
  induction ls with
  | nil => rfl
  | cons e ls ih => cases h : ExecutableSupplementV7.probe g F f w e <;> simp [ExecutableSupplementV7.search,List.find?,h,ih]

private theorem route_step (F : Finset E) (f : V → Option (Route V E)) (w : V) (e : E)
    (h : usable (((netPack g v k,mask k F),packTable v k f),(v w).val) (k e).val = true) :
    (true,maskXor (WTAP.Frontier.ParityCut.fit (netPack g v k).2.length
      (get (packTable v k f) (next (netPack g v k) (v w).val (k e).val)).2)
      (singletonMask (netPack g v k).2.length (k e).val)) =
      encodeRoute k (ExecutableSupplementV7.probe g F f w e) := by
  rw [usable_spec] at h
  rw [next_spec,get_pack,netPack_length]
  by_cases he : e ∈ F
  · by_cases ha : g.a e = w
    · simp [ExecutableSupplementV7.probe,he,ha] at h ⊢
      cases hp : f (g.b e) with
      | none => simp [hp] at h
      | some p => simp [hp,encodeRoute,fit_mask,singletonMask_mask,maskXor_mask,signature,xorSet]
    · by_cases hb : g.b e = w
      · simp [ExecutableSupplementV7.probe,he,ha,hb] at h ⊢
        cases hp : f (g.a e) with
        | none => simp [hp] at h
        | some p => simp [hp,encodeRoute,fit_mask,singletonMask_mask,maskXor_mask,signature,xorSet]
      · simp [ExecutableSupplementV7.probe,he,ha,hb] at h
  · simp [ExecutableSupplementV7.probe,he] at h

theorem extend_spec (F : Finset E) (f : V → Option (Route V E)) (w : V) :
    extend (((netPack g v k,mask k F),packTable v k f),(v w).val) =
      encodeRoute k (ExecutableSupplementV7.extend g F (es k) f w) := by
  unfold extend ExecutableSupplementV7.extend
  dsimp only
  rw [get_pack]
  cases hp : f w with
  | some p => simp [hp,encodeRoute,netPack_length,fit_mask]
  | none =>
    simp only [hp,encodeRoute,Bool.false_eq_true,ite_false]
    rw [find_spec,search_find]
    cases h : (es k).find? (fun e => (ExecutableSupplementV7.probe g F f w e).isSome) with
    | none => simp [encodeRoute,netPack_length,emptyMask_mask k]
    | some e =>
      have hb := List.find?_some h
      have hu := (usable_spec g v k F f w e).trans hb
      exact route_step g v k F f w e hu

theorem advance_spec (F : Finset E) (f : V → Option (Route V E)) :
    advance (netPack g v k,mask k F) (packTable v k f) =
      packTable v k (ExecutableSupplementV7.extend g F (es k) f) := by
  unfold advance packTable
  dsimp only
  rw [netPack_n]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨w,rfl⟩ := v.surjective i
  simpa only [Equiv.symm_apply_apply,packTable] using extend_spec g v k F f w

theorem initial_spec (F : Finset E) (R : Finset V) :
    initial ((netPack g v k,mask k F),mask v R) = packTable v k (fun w => if w ∈ R then some (w,[]) else none) := by
  unfold initial packTable
  dsimp only
  rw [netPack_n]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨w,rfl⟩ := v.surjective i
  rw [mask_get,netPack_length,emptyMask_mask k,Equiv.symm_apply_apply]
  by_cases hw : w ∈ R <;> simp [hw,encodeRoute,signature]

theorem table_iter_spec (F : Finset E) (R : Finset V) (l : ℕ) :
    (advance (netPack g v k,mask k F))^[l] (initial ((netPack g v k,mask k F),mask v R)) =
      packTable v k (fun w => lookup w (routes g F R (vs v) (es k) l)) := by
  induction l with
  | zero =>
    simp only [Function.iterate_zero_apply,routes,ExecutableSupplementV7.lookup_tabulate,vs_complete,ite_true]
    exact initial_spec g v k F R
  | succ l ih =>
    rw [Function.iterate_succ_apply',ih,advance_spec]
    simp [routes,ExecutableSupplementV7.lookup_tabulate,vs_complete]

theorem table_spec (F : Finset E) (R : Finset V) :
    table ((netPack g v k,mask k F),mask v R) =
      packTable v k (fun w => lookup w (routes g F R (vs v) (es k) (Fintype.card V))) := by
  have h := Fintype.card_congr v
  simp at h
  unfold table; simp only [netPack_n,← h]
  exact table_iter_spec g v k F R _


def pickSet (T : Finset V) (f : V → Option (Route V E)) (w : V) : Finset E :=
  if w ∈ T then (f w).elim ∅ (fun p => signature p.2) else ∅

def combineSet (T : Finset V) (f : V → Option (Route V E)) (ls : List V) (I : Finset E) : Finset E :=
  ls.foldl (fun s i => xorSet s (pickSet T f i)) I

theorem pick_spec (T : Finset V) (f : V → Option (Route V E)) (w : V) :
    pick m (mask v T) (packTable v k f) (v w).val = mask k (pickSet T f w) := by
  unfold pick pickSet
  rw [mask_get,get_pack]
  by_cases hw : w ∈ T
  · cases h : f w <;> simp [hw,h,encodeRoute,fit_mask]
  · simp [hw,emptyMask_mask k]

private theorem index_list_v : (vs v).map (fun w => (v w).val) = List.range n := by
  rw [vs,List.map_ofFn]
  symm
  simpa only [List.map_id] using (WTAP.Frontier.Codec.tabulate (f := id) (g := (fun w => (v w).val) ∘ v.symm) (fun i => by simp))

theorem fold_spec (T : Finset V) (f : V → Option (Route V E)) (ls : List V) (I : Finset E) :
    (ls.map (fun w => (v w).val)).foldl (fun s i => maskXor s (pick m (mask v T) (packTable v k f) i)) (mask k I) =
      mask k (combineSet T f ls I) := by
  induction ls generalizing I with
  | nil => rfl
  | cons w ls ih =>
    simp only [List.map_cons,List.foldl_cons,pick_spec,maskXor_mask,combineSet]
    exact ih _

theorem combine_spec (T : Finset V) (f : V → Option (Route V E)) :
    combine (netPack g v k) (mask v T) (packTable v k f) = mask k (combineSet T f (vs v) ∅) := by
  unfold combine
  rw [netPack_length,netPack_n,emptyMask_mask k,← index_list_v v]
  exact fold_spec v k T f (vs v) ∅

theorem combineSet_valid (F : Finset E) (R T : Finset V) (f : V → Option (Route V E))
    (hpath : ∀ w ∈ T, ∃ d l, f w = some (d,l) ∧ d ∈ R ∧ ExecutableSupplementV7.Path g F w d l)
    (ls : List V) (hn : ls.Nodup) (I : Finset E) (hI : I ⊆ F) :
    combineSet T f ls I ⊆ F ∧ ∀ S : Finset V, Disjoint R S →
      (combineSet T f ls I ∩ g.cut S).card % 2 = ((I ∩ g.cut S).card + ((ls.toFinset ∩ T) ∩ S).card) % 2 := by
  induction ls generalizing I with
  | nil => exact ⟨hI,fun S _ => by simp [combineSet]⟩
  | cons w ls ih =>
    have hp : pickSet T f w ⊆ F ∧ ∀ S : Finset V, Disjoint R S →
        (pickSet T f w ∩ g.cut S).card % 2 = if w ∈ T ∧ w ∈ S then 1 else 0 := by
      by_cases hw : w ∈ T
      · obtain ⟨d,l,he,hr,path⟩ := hpath w hw
        simpa [pickSet,hw,he] using signature_spec R path hr
      · simp [pickSet,hw]
    have hj := xorSet_subset hI hp.1
    have hl := ih (List.nodup_cons.mp hn).2 _ hj
    refine ⟨hl.1,fun S h => ?_⟩
    have hh := hl.2 S h
    unfold combineSet at hh ⊢
    simp only [List.foldl_cons,List.toFinset_cons]
    rw [hh]
    have hx := xorSet_cut_mod I (pickSet T f w) (g.cut S)
    have hp' := hp.2 S h
    have hw : w ∉ ls.toFinset := by simpa using (List.nodup_cons.mp hn).1
    by_cases hw' : w ∈ T ∧ w ∈ S
    · have hset : (insert w ls.toFinset ∩ T) ∩ S = insert w ((ls.toFinset ∩ T) ∩ S) := by
        ext x; by_cases hx : x = w <;> simp [hx,hw']
      rw [hset,card_insert_of_notMem (by simp [hw])]
      simp [hw'] at hp'
      omega
    · have hset : (insert w ls.toFinset ∩ T) ∩ S = (ls.toFinset ∩ T) ∩ S := by
        ext x; by_cases hx : x = w <;> simp [hx,hw,hw']
      rw [hset]
      simp [hw'] at hp'
      omega

/-- The selected mask is an actual parity subset satisfying all cuts disjoint
from the root set. This uses the verified breadth-first completeness theorem
and not any uniqueness-of-path or forest assumption. -/
theorem copies_valid (F : Finset E) (R T : Finset V)
    (hreach : ∀ w ∈ T, ∃ u ∈ R, First.Reach g F w u) :
    ∃ I ⊆ F, copies (((netPack g v k,mask k F),mask v R),mask v T) = mask k I ∧
      ∀ S : Finset V, Disjoint R S → (I ∩ g.cut S).card % 2 = (T ∩ S).card % 2 := by
  let f := fun w => lookup w (routes g F R (vs v) (es k) (Fintype.card V))
  have hpath (w : V) (hw : w ∈ T) : ∃ d l, f w = some (d,l) ∧ d ∈ R ∧ ExecutableSupplementV7.Path g F w d l := by
    obtain ⟨u,hu,path⟩ := hreach w hw
    have h := routes_complete g F (vs_complete v) (fun e _ => es_complete k e) path hu
    change (f w).isSome at h
    cases hp : f w with
    | none => simp [hp] at h
    | some p =>
      obtain ⟨d,l⟩ := p
      have hh := routes_sound g F R (vs v) (es k) _ hp
      exact ⟨d,l,rfl,hh.1,hh.2.1⟩
  have he : (vs v).toFinset = univ := by ext w; simp [vs_complete]
  obtain ⟨hi,hp⟩ := combineSet_valid g F R T f hpath (vs v) (vs_nodup v) ∅ (empty_subset _)
  refine ⟨combineSet T f (vs v) ∅,hi,?_,?_⟩
  · unfold copies
    rw [table_spec,combine_spec]
  · intro S hs
    simpa [he] using hp S hs

#print axioms table_spec
#print axioms copies_valid
end PCTSP.RuntimeCopies
