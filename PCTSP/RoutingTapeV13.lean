module

public import Mathlib.Data.List.GetD
public import PCTSP.RoutingRootV13

@[expose] public section

/-! Tape representation and exact cost of a list of path interiors. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

abbrev Q := MultiInput
abbrev E := ℕ × ℕ
abbrev Es := List E
abbrev Bs := Blocks ℕ
abbrev encE := encProd encUnary encUnary
abbrev encEs := encList encE
abbrev encP := encList encRat
abbrev encQ := multiEnc
abbrev encB := blocksEnc
abbrev Timed (f : MultiSolver) := ComputableInPolyTime f encQ encB

def edge (e : Fin N × Fin N) : E := (e.1.val,e.2.val)
def demands (ps : List (Fin N × Fin N)) := ps.map edge
def blocks (xs : Blocks (Fin N)) := xs.map (List.map Fin.val)
def out (a : Answer ps) := blocks a.blocks
def pack (d : Fin N → Fin N → ℚ) (π : Fin N → ℚ) (ps : List (Fin N × Fin N)) : Q :=
  (N,packMatrix d,List.ofFn π,demands ps)

theorem pack_eq : packMulti d π ps = pack d π ps := by
  simp [packMulti,pack,demands,edge,packMatrix,RuntimeSubtour.enum,List.ofFn_eq_map]

def Matches (d : Fin N → Fin N → ℚ) (k : ℕ) (f : MultiSolver) (S : Solver (Fin N)) :=
  ∀ (π : Fin N → ℚ), (∀ x, 0 ≤ π x) → ∀ ps, ps.length ≤ k → f (pack d π ps) = out (S π ps)

def vertices (q : Q) := List.range q.1
def walkEdges (q : Q) (b : Bs) := allArcs q.2.2.2 b
def visitedBy (q : Q) (b : Bs) := (q.2.2.2.zip b).flatMap stops
def price (q : Q) (b : Bs) :=
  ((walkEdges q b).map (fun e => distRaw q.2.1 e.1 e.2)).sum +
    ((vertices q).map (fun x => if x ∈ visitedBy q b then 0 else q.2.2.1.getD x 0)).sum

theorem pack_vertices : vertices (pack d π ps) = (List.finRange N).map Fin.val :=
  List.map_coe_finRange_eq_range.symm

theorem pack_edges : walkEdges (pack d π ps) (blocks xs) = demands (allArcs ps xs) := by
  simp only [walkEdges,pack,blocks,demands,allArcs,List.zip_map,List.flatMap_map,List.map_flatMap]
  apply congrArg (fun f => (ps.zip xs).flatMap f)
  funext p
  simp only [Prod.map,segments,edge,arcs]
  change ((p.1.1::p.2).map Fin.val).zip _ = _
  rw [← List.map_singleton,← List.map_append,List.zip_map]
  rfl

theorem pack_visits : visitedBy (pack d π ps) (blocks xs) =
    ((ps.zip xs).flatMap stops).map Fin.val := by
  simp [visitedBy,pack,blocks,demands,List.zip_map,List.flatMap_map,List.map_flatMap,
    Prod.map,stops,edge]

theorem prize_get (π : Fin N → ℚ) (x : Fin N) :
    (List.ofFn π).getD x.val 0 = π x := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem price_exact (hd : Split.Metric d) (a : Answer ps) :
    price (pack d π ps) (out a) = score d π a := by
  rw [price,out,pack_edges,pack_vertices,pack_visits,score,blocks_cost hd a.tracks]
  congr 1
  · simp [demands,edge,pack,List.map_map,Function.comp_def,distRaw_pack]
    rfl
  · unfold fee
    rw [← List.sum_ofFn,List.ofFn_eq_map,List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    have hh := blocks_sites a.tracks
    have he (l : List (Fin N)) : x.val ∈ l.map Fin.val ↔ x ∈ l := by
      rw [List.mem_map]
      exact ⟨fun ⟨y,h,e⟩ => Fin.ext e ▸ h,fun h => ⟨x,h,rfl⟩⟩
    simp only [Function.comp_apply,pack,he,prize_get,← hh,List.mem_toFinset]

theorem edges_time :
    ComputableInPolyTime (fun z : Q × Bs => walkEdges z.1 z.2)
      (encProd encQ encB) encEs := by
  let z := id' (encIn := encProd encQ encB)
  let r := id' (encIn := encProd encE citiesEnc)
  let l := (cons encUnary).comp (r.fst'.fst'.prod r.snd')
  let u := (cons encUnary).comp (r.fst'.snd'.prod (const []))
  let t := (listAppend encUnary).comp (r.snd'.prod u)
  exact (flatten _).comp ((map ((zip encUnary encUnary).comp (l.prod t))).comp
    ((zip encE citiesEnc).comp (z.fst'.snd'.snd'.snd'.prod z.snd')))

theorem visits_time :
    ComputableInPolyTime (fun z : Q × Bs => visitedBy z.1 z.2)
      (encProd encQ encB) citiesEnc := by
  let z := id' (encIn := encProd encQ encB)
  let r := id' (encIn := encProd encE citiesEnc)
  let t := (cons encUnary).comp (r.fst'.snd'.prod r.snd')
  exact (flatten _).comp ((map ((cons encUnary).comp (r.fst'.fst'.prod t))).comp
    ((zip encE citiesEnc).comp (z.fst'.snd'.snd'.snd'.prod z.snd')))

theorem price_time :
    ComputableInPolyTime (fun z : Q × Bs => price z.1 z.2) (encProd encQ encB) encRat := by
  let z := id' (encIn := encProd encQ encB)
  let t := id' (encIn := encProd (encProd encQ encB) encUnary)
  let p := listGetDWithInput t.fst'.fst'.snd'.snd'.fst' t.snd' 0
  let v := (decide_mem (visits_time.comp t.fst') t.snd').ite_decide (const 0) p
  exact rat_add' (rat_sum.comp (mapWithInput edges_time
    (distRaw_time.comp ((z.fst'.snd'.fst'.comp (fst _ _)).prod (snd _ _)))))
    (rat_sum.comp (listTabulate z.fst'.fst' v))

end PCTSP.RoutingReduction.Tape
