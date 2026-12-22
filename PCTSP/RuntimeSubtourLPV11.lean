module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeSubtourMathV11
public import PCTSP.RuntimeInputV9
public import PCTSP.RuntimeMetricOutputOracleV10
public import PCTSP.RuntimeMixedCorrectV10

@[expose] public section

/-! Native ordinary subtour-LP optimizer from a finite rational matrix.
It uses only the existing polynomial-time explicit flow LP, not the
general implicit separation premise or an ordinary TSP oracle. -/
namespace PCTSP.RuntimeSubtour
open Finset Model Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow
open CompactLPSolverV8
open CompactLPSolverV8.GraphTape (BareInput bareInputEnc Vertex Edge vertexEnc edgeEnc)
set_option maxHeartbeats 1500000
abbrev MatrixTape := List (List ℚ)
abbrev matrixEnc := encList (encList encRat)
abbrev coordsEnc := encProd encUnary encUnary

def distRaw (D : MatrixTape) (a b : ℕ) : ℚ := (D.getD a []).getD b 0
def shiftRaw (D : MatrixTape) (a b : ℕ) : ℚ := distRaw D a b + if a = b then 0 else 1
def prizeRaw (D : MatrixTape) (a : ℕ) : ℚ := 2*shiftRaw D 0 a+1
def vertexRaw (D : MatrixTape) (a : ℕ) : Vertex := (a,prizeRaw D a)
def edgeRaw (D : MatrixTape) (ab : ℕ × ℕ) : GraphTape.Edge :=
  (ab.2 + D.length*ab.1,(vertexRaw D ab.1,(vertexRaw D ab.2,shiftRaw D ab.1 ab.2)))

def pairList (D : MatrixTape) :=
  GraphTape.pairs (List.range D.length) (List.range D.length)
def graphTape (D : MatrixTape) : BareInput :=
  (vertexRaw D 0,((List.range D.length).map (vertexRaw D),(pairList D).map (edgeRaw D)))

theorem distRaw_time : ComputableInPolyTime (fun z : MatrixTape × (ℕ × ℕ) => distRaw z.1 z.2.1 z.2.2)
    (encProd matrixEnc coordsEnc) encRat := by
  let z := id' (encIn := encProd matrixEnc coordsEnc)
  exact listGetDWithInput (listGetDWithInput z.fst' z.snd'.fst' []) z.snd'.snd' 0

theorem shiftRaw_time : ComputableInPolyTime (fun z : MatrixTape × (ℕ × ℕ) => shiftRaw z.1 z.2.1 z.2.2)
    (encProd matrixEnc coordsEnc) encRat := by
  let z := id' (encIn := encProd matrixEnc coordsEnc)
  exact rat_add' distRaw_time ((z.snd'.fst'.decide_eq' z.snd'.snd').ite_decide (const 0) (const 1))

theorem prizeRaw_time : ComputableInPolyTime (fun z : MatrixTape × ℕ => prizeRaw z.1 z.2)
    (encProd matrixEnc encUnary) encRat := by
  let z := id' (encIn := encProd matrixEnc encUnary)
  exact rat_add' (rat_mul' (const 2) (shiftRaw_time.comp (z.fst'.prod ((const 0).prod z.snd')))) (const 1)

theorem vertexRaw_time : ComputableInPolyTime (fun z : MatrixTape × ℕ => vertexRaw z.1 z.2)
    (encProd matrixEnc encUnary) vertexEnc := by
  exact (unary_to_binary.comp (snd _ _)).prod prizeRaw_time

theorem edgeRaw_time : ComputableInPolyTime (fun z : MatrixTape × (ℕ × ℕ) => edgeRaw z.1 z.2)
    (encProd matrixEnc coordsEnc) edgeEnc := by
  let z := id' (encIn := encProd matrixEnc coordsEnc)
  have he := unary_add' z.snd'.snd' (unary_mul' (length_list' z.fst') z.snd'.fst')
  exact (unary_to_binary.comp he).prod ((vertexRaw_time.comp (z.fst'.prod z.snd'.fst')).prod
    ((vertexRaw_time.comp (z.fst'.prod z.snd'.snd')).prod shiftRaw_time))

theorem pairList_time : ComputableInPolyTime pairList matrixEnc (encList coordsEnc) := by
  let t := range.comp (length_list' (id' (encIn := matrixEnc)))
  exact (GraphTape.pairs_time encUnary encUnary).comp (t.prod t)

theorem graphTape_time : ComputableInPolyTime graphTape matrixEnc bareInputEnc := by
  exact (vertexRaw_time.comp (id'.prod (const 0))).prod
    ((mapWithInput (range.comp (length_list' (id' (encIn := matrixEnc)))) vertexRaw_time).prod
      (mapWithInput pairList_time edgeRaw_time))

def eraseRaw (ab : ℕ × ℕ) (q : ℚ) : ℚ := if ab.1 = ab.2 then 0 else q
def solve (D : MatrixTape) : Bool × List ℚ :=
  let ans := GraphTape.solveGraphPrimal (graphTape D)
  (ans.1, ((pairList D).zip ans.2.1).map fun w => eraseRaw w.1 w.2)

theorem solve_time : ComputableInPolyTime solve matrixEnc (encProd encBool (encList encRat)) := by
  have t := GraphTape.solveGraphPrimal_time.comp graphTape_time
  let q := id' (encIn := encProd coordsEnc encRat)
  have z : ComputableInPolyTime (fun w : (ℕ × ℕ) × ℚ => eraseRaw w.1 w.2)
      (encProd coordsEnc encRat) encRat :=
    (q.fst'.fst'.decide_eq' q.fst'.snd').ite_decide (const 0) q.snd'
  exact t.fst'.prod ((map z).comp ((zip coordsEnc encRat).comp (pairList_time.prod t.snd'.fst')))

section Refinement
variable {n : ℕ} (d : Fin n → Fin n → ℚ)
def enum (n : ℕ) : List (Fin n) := List.finRange n
def enumE (n : ℕ) : List (Fin n × Fin n) := GraphTape.pairs (enum n) (enum n)
def packMatrix : MatrixTape := (enum n).map fun a => (enum n).map (d a)
def eID (ab : Fin n × Fin n) : ℕ := ab.2.val + n*ab.1.val

theorem enum_in (a : Fin n) : a ∈ enum n := by simp [enum]
theorem enum_nodup : (enum n).Nodup := by simp [enum,List.nodup_finRange]
theorem enumE_in (e : Fin n × Fin n) : e ∈ enumE n := by
  rcases e with ⟨a,b⟩
  apply List.mem_flatMap.mpr
  exact ⟨a,enum_in a,List.mem_map_of_mem (enum_in b)⟩

theorem enumE_nodup : (enumE n).Nodup := by
  unfold enumE GraphTape.pairs
  rw [List.nodup_flatMap]
  constructor
  · intro a ha; exact enum_nodup.map (fun _ _ h => Prod.mk.inj h |>.2)
  · apply enum_nodup.imp
    intro a b hab
    simp only [Function.onFun,List.disjoint_left,List.mem_map]
    rintro e ⟨u,_,rfl⟩ ⟨v,_,he⟩
    exact hab (Prod.mk.inj he |>.1.symm)

theorem eID_injective : Function.Injective (@eID n) := by
  intro a b h
  apply (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).injective
  exact Fin.ext h

theorem packMatrix_length : (packMatrix d).length = n := by simp [packMatrix,enum]
theorem enum_values : (enum n).map Fin.val = List.range n := by
  exact List.map_coe_finRange_eq_range

theorem distRaw_pack (a b : Fin n) : distRaw (packMatrix d) a.val b.val = d a b := by
  simp only [distRaw,packMatrix]
  have h : ((enum n).map fun a => (enum n).map (d a)).getD a.val [] = (enum n).map (d a) := by
    rw [List.getD_eq_getElem _ _ (by simp [enum]),List.getElem_map]
    simp [enum]
  rw [h,List.getD_eq_getElem _ _ (by simp [enum]),List.getElem_map]
  simp [enum]

theorem shiftRaw_pack (a b : Fin n) : shiftRaw (packMatrix d) a.val b.val = shifted d a b := by
  rw [shiftRaw,distRaw_pack,shifted]
  simp [Fin.val_inj]

variable (r : Fin n) (hr : r.val = 0)
include hr in
theorem vertexRaw_pack (a : Fin n) :
    vertexRaw (packMatrix d) a.val = GraphTape.vertexRecord Fin.val (prize d r) a := by
  unfold vertexRaw prizeRaw GraphTape.vertexRecord prize
  rw [← hr,shiftRaw_pack]

include hr in
theorem edgeRaw_pack (ab : Fin n × Fin n) :
    edgeRaw (packMatrix d) (ab.1.val,ab.2.val) =
      GraphTape.edgeRecord (pairs (Fin n)) Fin.val eID (pairCost (shifted d)) (prize d r) ab := by
  unfold edgeRaw GraphTape.edgeRecord
  rw [packMatrix_length,vertexRaw_pack d r hr,vertexRaw_pack d r hr,shiftRaw_pack]
  rfl

theorem pairList_pack :
    pairList (packMatrix d) = (enumE n).map (fun ab => (ab.1.val,ab.2.val)) := by
  unfold pairList enumE
  rw [packMatrix_length,← enum_values (n:=n)]
  simp [GraphTape.pairs,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

include hr in
theorem graphTape_pack :
    graphTape (packMatrix d) =
      GraphTape.encodeBareGraph (pairs (Fin n)) r (pairCost (shifted d)) (prize d r)
        Fin.val eID (enum n) (enumE n) := by
  unfold graphTape GraphTape.encodeBareGraph GraphTape.encodeGraph
  simp only
  rw [packMatrix_length,pairList_pack,← enum_values (n:=n)]
  apply Prod.ext
  · rw [← hr,vertexRaw_pack d r hr]
  · apply Prod.ext
    · simp [List.map_map,Function.comp_def,vertexRaw_pack d r hr]
    · simp [List.map_map,Function.comp_def,edgeRaw_pack d r hr]

theorem zip_erase (q : Fin n × Fin n → ℚ) (es : List (Fin n × Fin n)) :
    (((es.map (fun ab => (ab.1.val,ab.2.val))).zip (es.map q)).map
      (fun p => eraseRaw p.1 p.2)) = es.map (Split.eraseLoops q) := by
  induction es with
  | nil => rfl
  | cons ab es ih =>
    cases ab
    simp only [List.map_cons,List.zip_cons_cons]
    congr 1
    · simp [eraseRaw,Split.eraseLoops,Fin.val_inj]

/-- The actual matrix solver returns one exact subtour optimum, against
every feasible rational subtour comparator, on all finite metrics. -/
theorem solve_spec (hm : Split.Metric d) (hn : 1 < n) :
    ∃ q : Fin n × Fin n → ℚ, solve (packMatrix d) = (true,(enumE n).map q) ∧
      Split.Subtour univ q ∧ ∀ z, Split.Subtour univ z → Split.length d q ≤ Split.length d z := by
  let r : Fin n := ⟨0,by omega⟩
  have hr : r.val = 0 := rfl
  obtain ⟨x,y,hans,hf,ho⟩ := GraphTape.solveGraphPrimal_spec (pairs (Fin n)) r
    (pairCost (shifted d)) (prize d r) Fin.val eID (enum n) (enumE n)
    Fin.val_injective eID_injective enum_nodup enumE_nodup enum_in enumE_in
    (fun e => (shifted_metric hm).nonneg e.1 e.2) (prize_nonneg hm r)
  have hopt (u : Fin n × Fin n → ℚ) (v : Fin n → ℚ) (hu : Feasible (pairs (Fin n)) r u v) :=
    ho (fun e => (u e : ℝ)) (fun a => (v a : ℝ)) (RuntimeMixed.cast_feasible hu)
  have hb (u : Fin n × Fin n → ℚ) (v : Fin n → ℚ) (hu : Feasible (pairs (Fin n)) r u v) :
    lp (pairCost (shifted d)) (prize d r) y x ≤ lp (pairCost (shifted d)) (prize d r) v u := by
      have h := hopt u v hu
      rw [RuntimeMixed.realLP_cast] at h
      exact_mod_cast h
  obtain ⟨_,hq,hmin⟩ := optimize_subtour hm (by simpa using hn) r hf hb
  refine ⟨Split.eraseLoops x,?_,hq,hmin⟩
  unfold solve
  rw [graphTape_pack d r hr,hans,pairList_pack]
  simp [zip_erase]
end Refinement

#print axioms solve_time
#print axioms solve_spec
end PCTSP.RuntimeSubtour
