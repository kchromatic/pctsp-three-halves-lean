module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeMetricShortcutV11
public import PCTSP.RuntimeSubtourLPV11
public import Mathlib.Data.List.NodupEquivFin

@[expose] public section

/-! A direct matrix input for the ordinary metric PCTSP endpoint. The
complete graph representation includes both orientations and zero loops.
No graph construction or edge-labelling equivalence is required from the
caller. -/
namespace PCTSP.RuntimeMetricTour
open Finset Model Ordered
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeSubtour

abbrev MetricInput := MatrixTape × (ℕ × List ℚ)
abbrev metricInputEnc := encProd matrixEnc (encProd encUnary (encList encRat))

def graphInput (p : MetricInput) : RuntimeInputV9.Input :=
  ((p.1.length,pairList p.1),
    (p.2.1,((pairList p.1).map (fun ab => distRaw p.1 ab.1 ab.2),p.2.2)))

theorem graphInput_time : ComputableInPolyTime graphInput metricInputEnc RuntimeInputV9.inputEnc := by
  let p := id' (encIn := metricInputEnc)
  exact ((length_list' p.fst').prod (pairList_time.comp p.fst')).prod
    (p.snd'.fst'.prod ((mapWithInput (pairList_time.comp p.fst')
      (distRaw_time.comp ((p.fst'.comp (fst _ _)).prod (snd _ _)))).prod p.snd'.snd'))

def dist (p : MetricInput) (a b : Fin p.1.length) : ℚ := distRaw p.1 a.val b.val

def validMatrix (p : MetricInput) : Prop :=
  p.2.1 < p.1.length ∧ p.2.2.length = p.1.length ∧
  (∀ q ∈ p.2.2, 0 ≤ q) ∧ Split.Metric (dist p)

/-- Enumeration of the matrix arcs in the very order used by the raw compiler. -/
theorem pairs_eq (D : MatrixTape) :
    pairList D = (enumE D.length).map (fun ab => (ab.1.val,ab.2.val)) := by
  unfold pairList enumE
  rw [← enum_values (n:=D.length)]
  simp [CompactLPSolverV8.GraphTape.pairs,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem graphInput_valid (p : MetricInput) (h : validMatrix p) : RuntimeInputV9.Valid (graphInput p) := by
  constructor
  · exact h.1
  · intro a ha
    change a ∈ pairList p.1 at ha
    rw [pairs_eq] at ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨b.1.isLt,b.2.isLt⟩
  · simp [graphInput,RuntimeInputV9.costs,RuntimeInputV9.m]
  · exact h.2.1
  · intro q hq
    change q ∈ (pairList p.1).map (fun ab => distRaw p.1 ab.1 ab.2) at hq
    rw [pairs_eq,List.map_map] at hq
    obtain ⟨ab,_,rfl⟩ := List.mem_map.mp hq
    exact h.2.2.2.nonneg ab.1 ab.2
  · exact h.2.2.1

def graphInput_pairMetric (p : MetricInput) (h : validMatrix p) :
    PairMetric (graphInput p) (graphInput_valid p h) (dist p) := by
  let es := enumE p.1.length
  have he : pairList p.1 = es.map (fun ab => (ab.1.val,ab.2.val)) := pairs_eq p.1
  have hlen : RuntimeInputV9.m (graphInput p) = es.length := by
    change (pairList p.1).length = es.length
    rw [he,List.length_map]
  let e : Fin (RuntimeInputV9.m (graphInput p)) ≃ Fin es.length := finCongr hlen
  let eq : Fin es.length ≃ (Fin p.1.length × Fin p.1.length) :=
    List.Nodup.getEquivOfForallMemList es (enumE_nodup (n:=p.1.length)) (fun x => enumE_in x)
  let lab := e.trans eq
  have hentry (i : Fin (RuntimeInputV9.m (graphInput p))) :
      (pairList p.1).get i = ((lab i).1.val,(lab i).2.val) := by
    change (pairList p.1)[i.val] = ((es.get (e i)).1.val,(es.get (e i)).2.val)
    have hh := congrArg (fun l : List (ℕ × ℕ) => l.getD i.val (0,0)) he
    change (pairList p.1).getD i.val (0,0) =
      (es.map (fun ab => (ab.1.val,ab.2.val))).getD i.val (0,0) at hh
    have hi : i.val < (pairList p.1).length := i.isLt
    have hj : i.val < (es.map (fun ab => (ab.1.val,ab.2.val))).length := by
      rw [← he]; exact hi
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,List.getElem_map] at hh
    exact hh
  refine ⟨lab,?_,?_,?_,h.2.2.2⟩
  · intro i
    apply Fin.ext
    exact (congrArg Prod.fst (hentry i)).symm
  · intro i
    apply Fin.ext
    exact (congrArg Prod.snd (hentry i)).symm
  · intro i
    change distRaw p.1 (lab i).1.val (lab i).2.val =
      ((pairList p.1).map (fun ab => distRaw p.1 ab.1 ab.2)).getD i.val 0
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using (show i.val < (pairList p.1).length from i.isLt)),List.getElem_map]
    rw [show (pairList p.1)[i.val] = ((lab i).1.val,(lab i).2.val) from hentry i]

def runMatrix (A : RuntimeInputV9.Input → RuntimePipeline.Output) (p : MetricInput) :
    Bool × List ℕ := runShortcut A (graphInput p)

theorem runMatrix_time {A : RuntimeInputV9.Input → RuntimePipeline.Output}
    (ht : ComputableInPolyTime A RuntimeInputV9.inputEnc RuntimePipeline.outputEnc) :
    ComputableInPolyTime (runMatrix A) metricInputEnc shortcutOutputEnc :=
  (runShortcut_time ht).comp graphInput_time

/-- A direct native matrix endpoint, using an actual PCTSP solver on the
constructed complete graph. -/
theorem matrix_shortcut_spec {A : RuntimeInputV9.Input → RuntimePipeline.Output} {ρ : ℚ}
    (p : MetricInput) (h : validMatrix p)
    (hq : RuntimePipeline.Correct (graphInput p) (graphInput_valid p h) (A (graphInput p)) ρ) :
    ∃ (W : Finset (Fin p.1.length)) (ys : List (Fin p.1.length)) (m : Fin p.1.length × Fin p.1.length → ℕ),
      let r : Fin p.1.length := ⟨p.2.1,h.1⟩
      let π := fun a : Fin p.1.length => p.2.2.getD a.val 0
      runMatrix A p = (true,(r::ys).map Fin.val) ∧
      Trace (pairs _) r r (r::ys) m ∧ (r::ys).Nodup ∧ (r::ys).toFinset = W ∧
      (∀ U j, Simple r [] U j → value (pairCost (dist p)) π W m ≤ ρ * value (pairCost (dist p)) π U j) := by
  obtain ⟨W,ys,m,hr,ht,hn,hv,_,hc⟩ := runShortcut_spec (graphInput p) (graphInput_valid p h)
    (graphInput_pairMetric p h) hq
  exact ⟨W,ys,m,hr,ht,hn,hv,hc⟩

/-- Unconditional computational certificate on the direct distance-matrix input. -/
theorem uniform_matrix_three_halves :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime (runMatrix (RuntimePipeline.run K)) metricInputEnc shortcutOutputEnc ∧
      ∀ p (h : validMatrix p),
        ∃ (W : Finset (Fin p.1.length)) (ys : List (Fin p.1.length))
          (m : Fin p.1.length × Fin p.1.length → ℕ),
          let r : Fin p.1.length := ⟨p.2.1,h.1⟩
          let π := fun a : Fin p.1.length => p.2.2.getD a.val 0
          runMatrix (RuntimePipeline.run K) p = (true,(r::ys).map Fin.val) ∧
          Trace (pairs _) r r (r::ys) m ∧ (r::ys).Nodup ∧ (r::ys).toFinset = W ∧
          (∀ U j, Simple r [] U j →
            value (pairCost (dist p)) π W m ≤ (3/2) * value (pairCost (dist p)) π U j) := by
  obtain ⟨K,ht,hc⟩ := RuntimePipeline.uniform_three_halves
  exact ⟨K,runMatrix_time ht,fun p h => matrix_shortcut_spec p h
    (hc (graphInput p) (graphInput_valid p h) (graphInput_pairMetric p h).connected)⟩

#print axioms uniform_matrix_three_halves
#print axioms graphInput_time
#print axioms graphInput_pairMetric
#print axioms matrix_shortcut_spec
end PCTSP.RuntimeMetricTour
