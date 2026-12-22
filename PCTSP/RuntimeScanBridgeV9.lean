module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeScanV9
public import PCTSP.RuntimeGraphOpsSpecV9
public import PCTSP.GrowthV8Trace

@[expose] public section

namespace PCTSP.RuntimeScan
open Finset WTAP.Frontier.Flow RuntimeGraphOps

/-- The indexed machine loop is precisely backward replay of the list. -/
theorem scan_eq_replay (p : Input) : scan p = replay p := by
  let d : Merge := (([],[]),0)
  let ls := p.1.2
  have h : (List.range ls.length).map (fun i => ls.getD (ls.length-(i+1)) d) = ls.reverse := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_map,List.getElem_range,List.getElem_reverse,List.getD_eq_getElem]
      congr 1
      · omega
      · simp at hi; omega
  unfold scan replay
  change (List.range ls.length).foldl (fun s i => visit p.1.1 s (ls.getD (ls.length-(i+1)) d)) (init p) = _
  rw [← List.foldl_map,h,List.foldl_reverse]

abbrev TypedMerge (V E : Type) := (Finset V × Finset V) × E
abbrev TypedState (V E : Type) := Finset V × (Finset E × Finset E)
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)

def typedVisit (s : TypedState V E) (x : TypedMerge V E) : TypedState V E :=
  let a := decide (Disjoint x.1.1 s.1)
  let b := decide (Disjoint x.1.2 s.1)
  if a = b then s else
  (insert (if a then g.a x.2 else g.b x.2) s.1,
    insert x.2 s.2.1,if a then insert x.2 s.2.2 else s.2.2.erase x.2)

def typedReplay (ls : List (TypedMerge V E)) (R : Finset V) : TypedState V E :=
  ls.foldr (fun x s => typedVisit g s x) (R,∅,∅)

def packMerge (x : TypedMerge V E) : Merge := ((mask v x.1.1,mask v x.1.2),(k x.2).val)
def packState (s : TypedState V E) : State := (mask v s.1,mask k s.2.1,mask k s.2.2)
def packInput (ls : List (TypedMerge V E)) (R : Finset V) : Input := ((netPack g v k,ls.map (packMerge v k)),mask v R)

omit [Fintype V] in
theorem visit_spec (s : TypedState V E) (x : TypedMerge V E) :
    visit (netPack g v k) (packState v k s) (packMerge v k x) = packState v k (typedVisit g s x) := by
  rcases s with ⟨R,F,H⟩
  rcases x with ⟨⟨A,B⟩,e⟩
  simp only [visit,packState,packMerge,maskDisjoint_mask,typedVisit]
  by_cases ha : Disjoint A R <;> by_cases hb : Disjoint B R <;>
    simp only [ha,hb,decide_true,decide_false,Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false]
  · rw [netPack_record]
    change (maskInsert (mask v R) (v (g.a e)).val,maskInsert (mask k F) (k e).val,maskInsert (mask k H) (k e).val) = _
    simp only [maskInsert_mask]
  · rw [netPack_record]
    change (maskInsert (mask v R) (v (g.b e)).val,maskInsert (mask k F) (k e).val,maskErase (mask k H) (k e).val) = _
    simp only [maskInsert_mask,maskErase_mask]

omit [Fintype V] in
theorem foldr_spec (ls : List (TypedMerge V E)) (s : TypedState V E) :
    (ls.map (packMerge v k)).foldr (fun x s => visit (netPack g v k) s x) (packState v k s) =
      packState v k (ls.foldr (fun x s => typedVisit g s x) s) := by
  induction ls with
  | nil => rfl
  | cons x ls ih => simp only [List.map_cons,List.foldr_cons,ih,visit_spec]

omit [Fintype V] in
theorem scan_spec (ls : List (TypedMerge V E)) (R : Finset V) :
    scan (packInput g v k ls R) = packState v k (typedReplay g ls R) := by
  rw [scan_eq_replay]
  unfold replay typedReplay packInput init
  rw [netPack_length,emptyMask_mask k]
  exact foldr_spec g v k ls (R,∅,∅)

#print axioms scan_spec
end PCTSP.RuntimeScan
