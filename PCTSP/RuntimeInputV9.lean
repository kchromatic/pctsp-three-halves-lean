module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeLPGraphAutoV8
public import PCTSP.RuntimeOddCutAdapterV8
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

@[expose] public section

/-!
Shared finite list input for the native graph algorithm. Each edge record is
identified by its position, so parallel edges are retained. The capacity field
of the native WTAP network is initialized to zero: each phase installs its
own capacities. Costs and penalties are binary rationals, vertex indices and
the number of vertices are unary.
-/
namespace PCTSP.RuntimeInputV9
open Turing.MultiTapeTM ComputableInPolyTime
open WTAP.Frontier.Flow
open CompactLPSolverV8
open CompactLPSolverV8.GraphTape

abbrev Topology := ℕ × List (ℕ × ℕ)
abbrev topologyEnc := encProd encUnary (encList (encProd encUnary encUnary))
abbrev Input := Topology × (ℕ × (List ℚ × List ℚ))
abbrev ratListEnc := encList encRat
abbrev inputEnc := encProd topologyEnc (encProd encUnary (encProd ratListEnc ratListEnc))
abbrev Primal := Bool × (List ℚ × List ℚ)
abbrev primalEnc := encProd encBool (encProd ratListEnc ratListEnc)

def n (p : Input) := p.1.1
def m (p : Input) := p.1.2.length
def root (p : Input) := p.2.1
def costs (p : Input) := p.2.2.1
def prizes (p : Input) := p.2.2.2
def ends (p : Input) (i : ℕ) := p.1.2.getD i (0,0)

def rawNet (p : Input) : Net := (n p,p.1.2.map fun a => (a,0))

theorem n_time : ComputableInPolyTime n inputEnc encUnary := (fst _ _).fst'
theorem m_time : ComputableInPolyTime m inputEnc encUnary :=
  length_list' (fst _ _).snd'
theorem root_time : ComputableInPolyTime root inputEnc encUnary := (snd _ _).fst'
theorem costs_time : ComputableInPolyTime costs inputEnc ratListEnc := (snd _ _).snd'.fst'
theorem prizes_time : ComputableInPolyTime prizes inputEnc ratListEnc := (snd _ _).snd'.snd'
theorem ends_time : ComputableInPolyTime (fun z : Input × ℕ => ends z.1 z.2)
    (encProd inputEnc encUnary) (encProd encUnary encUnary) :=
  listGetDWithInput (fst _ _).fst'.snd' (snd _ _) (0,0)
theorem rawNet_time : ComputableInPolyTime rawNet inputEnc netEnc :=
  n_time.prod ((map (id'.prod (const 0))).comp (fst _ _).snd')

def rootMask (p : Input) : List Bool :=
  (List.range (n p)).map fun i => decide (i = root p)

theorem rootMask_time : ComputableInPolyTime rootMask inputEnc (encList encBool) :=
  listTabulate n_time ((snd _ _).decide_eq' (root_time.comp (fst _ _)))

def vertex (p : Input) (i : ℕ) : CompactLPSolverV8.GraphTape.Vertex :=
  (i, (prizes p).getD i 0)

def edge (p : Input) (i : ℕ) : CompactLPSolverV8.GraphTape.Edge :=
  (i,(vertex p (ends p i).1,(vertex p (ends p i).2,(costs p).getD i 0)))

def lpTape (p : Input) : CompactLPSolverV8.GraphTape.BareInput :=
  (vertex p (root p),
    ((List.range (n p)).map (vertex p),(List.range (m p)).map (edge p)))

theorem vertex_time : ComputableInPolyTime (fun z : Input × ℕ => vertex z.1 z.2)
    (encProd inputEnc encUnary) CompactLPSolverV8.GraphTape.vertexEnc :=
  (unary_to_binary.comp (snd _ _)).prod
    (listGetDWithInput (prizes_time.comp (fst _ _)) (snd _ _) 0)

theorem edge_time : ComputableInPolyTime (fun z : Input × ℕ => edge z.1 z.2)
    (encProd inputEnc encUnary) CompactLPSolverV8.GraphTape.edgeEnc := by
  let p := fst inputEnc encUnary
  let i := snd inputEnc encUnary
  exact (unary_to_binary.comp i).prod
    ((vertex_time.comp (p.prod ends_time.fst')).prod
      ((vertex_time.comp (p.prod ends_time.snd')).prod
        (listGetDWithInput (costs_time.comp p) i 0)))

theorem lpTape_time : ComputableInPolyTime lpTape inputEnc CompactLPSolverV8.GraphTape.bareInputEnc :=
  (vertex_time.comp (id'.prod root_time)).prod
    ((listTabulate n_time vertex_time).prod (listTabulate m_time edge_time))

def solveLP (p : Input) : Primal := CompactLPSolverV8.GraphTape.solveGraphPrimal (lpTape p)
theorem solveLP_time : ComputableInPolyTime solveLP inputEnc primalEnc :=
  CompactLPSolverV8.GraphTape.solveGraphPrimal_time.comp lpTape_time

/-- Uniform multipliers for either budget choice. -/
def scaleList (q : ℚ) (xs : List ℚ) : List ℚ := xs.map fun x => q*x

theorem scaleList_time : ComputableInPolyTime (fun z : ℚ × List ℚ => scaleList z.1 z.2)
    (encProd encRat ratListEnc) ratListEnc := by
  unfold scaleList
  exact mapWithInput (snd _ _) (rat_mul' (fst _ _).fst' (snd _ _))

def firstBudget (p : Input) : List ℚ := scaleList (3/8) (prizes p)
def secondBudget (p : Input) : List ℚ := scaleList (1/4) (prizes p)

theorem firstBudget_time : ComputableInPolyTime firstBudget inputEnc ratListEnc :=
  scaleList_time.comp ((const (3/8)).prod prizes_time)
theorem secondBudget_time : ComputableInPolyTime secondBudget inputEnc ratListEnc :=
  scaleList_time.comp ((const (1/4)).prod prizes_time)

/-- Binary input constraints, sufficient to interpret the topology as a
labelled graph whose vertex labels are Fin n and edge labels are Fin m. -/
structure Valid (p : Input) : Prop where
  root_lt : root p < n p
  endpoints_lt : ∀ a ∈ p.1.2, a.1 < n p ∧ a.2 < n p
  costs_len : (costs p).length = m p
  prizes_len : (prizes p).length = n p
  costs_nonneg : ∀ a ∈ costs p, 0 ≤ a
  prizes_nonneg : ∀ a ∈ prizes p, 0 ≤ a

def typedRoot (p : Input) (h : Valid p) : Fin (n p) := ⟨root p,h.root_lt⟩
def typedGraph (p : Input) (h : Valid p) : Graph (Fin (n p)) (Fin (m p)) where
  a i := ⟨(p.1.2.get i).1,(h.endpoints_lt _ (List.get_mem ..)).1⟩
  b i := ⟨(p.1.2.get i).2,(h.endpoints_lt _ (List.get_mem ..)).2⟩
def typedCost (p : Input) (e : Fin (m p)) : ℚ := (costs p).getD e.val 0
def typedPrize (p : Input) (v : Fin (n p)) : ℚ := (prizes p).getD v.val 0

theorem mapRange_eq_ofFn {A : Type} (N : ℕ) (f : ℕ → A) :
    (List.range N).map f = List.ofFn (fun i : Fin N => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem rawNet_n (p : Input) : (rawNet p).1 = n p := rfl
theorem rawNet_m (p : Input) : (rawNet p).2.length = m p := by simp [rawNet,m]

theorem rawNet_record (p : Input) (i : ℕ) : record (rawNet p) i = (ends p i,0) := by
  unfold record rawNet ends
  exact List.getD_map _ (0,0) (fun a => (a,0))

theorem rawNet_typedEnds (p : Input) (h : Valid p) (e : Fin (m p)) :
    (record (rawNet p) e.val).1 =
      ((typedGraph p h |>.a e).val,(typedGraph p h |>.b e).val) := by
  rw [rawNet_record]
  change p.1.2.getD e.val (0,0) = p.1.2.get e
  exact List.getD_eq_get _ _ e

theorem typedCost_nonneg (p : Input) (h : Valid p) : ∀ e, 0 ≤ typedCost p e := by
  intro e
  unfold typedCost
  rw [List.getD_eq_getElem _ _ (by rw [h.costs_len]; exact e.isLt)]
  exact h.costs_nonneg _ (List.getElem_mem _)

theorem typedPrize_nonneg (p : Input) (h : Valid p) : ∀ v, 0 ≤ typedPrize p v := by
  intro v
  unfold typedPrize
  rw [List.getD_eq_getElem _ _ (by rw [h.prizes_len]; exact v.isLt)]
  exact h.prizes_nonneg _ (List.getElem_mem _)

theorem rootMask_eq (p : Input) (h : Valid p) :
    rootMask p = List.ofFn (fun v : Fin (n p) => decide (v = typedRoot p h)) := by
  rw [rootMask,mapRange_eq_ofFn]
  congr 1

theorem rootMask_length (p : Input) : (rootMask p).length = n p := by
  simp [rootMask]

theorem costs_eq (p : Input) (h : Valid p) :
    costs p = List.ofFn (typedCost p) := by
  apply List.ext_getElem
  · simp [h.costs_len]
  · intro i hi hj
    rw [List.getElem_ofFn]
    unfold typedCost
    exact (List.getD_eq_getElem _ _ hi).symm

theorem prizes_eq (p : Input) (h : Valid p) :
    prizes p = List.ofFn (typedPrize p) := by
  apply List.ext_getElem
  · simp [h.prizes_len]
  · intro i hi hj
    rw [List.getElem_ofFn]
    unfold typedPrize
    exact (List.getD_eq_getElem _ _ hi).symm

theorem budget1_eq (p : Input) (h : Valid p) :
    firstBudget p = List.ofFn (fun v : Fin (n p) => 3*typedPrize p v/8) := by
  unfold firstBudget scaleList
  rw [prizes_eq p h]
  simp [List.map_ofFn]
  funext v
  simp only [Function.comp_apply]
  ring

theorem budget2_eq (p : Input) (h : Valid p) :
    secondBudget p = List.ofFn (fun v : Fin (n p) => typedPrize p v/4) := by
  unfold secondBudget scaleList
  rw [prizes_eq p h]
  simp [List.map_ofFn]
  funext v
  simp only [Function.comp_apply]
  ring

theorem vertex_eq (p : Input) (v : Fin (n p)) :
    vertex p v.val = vertexRecord Fin.val (typedPrize p) v := rfl

theorem edge_eq (p : Input) (h : Valid p) (e : Fin (m p)) :
    edge p e.val = edgeRecord (typedGraph p h) Fin.val Fin.val (typedCost p) (typedPrize p) e := by
  unfold edge ends
  rw [List.getD_eq_get _ _ e]
  rfl

/-- The data tape from simple topology and rational arrays is exactly the
graph tape for the same finite typed PCTSP instance. -/
theorem lpTape_eq (p : Input) (h : Valid p) :
    lpTape p = encodeBareGraph (typedGraph p h) (typedRoot p h) (typedCost p)
      (typedPrize p) Fin.val Fin.val (List.finRange (n p)) (List.finRange (m p)) := by
  unfold lpTape encodeBareGraph encodeGraph
  rw [mapRange_eq_ofFn,mapRange_eq_ofFn,List.ofFn_eq_map,List.ofFn_eq_map]
  simp only [vertex_eq, edge_eq p h]
  rfl

/-- Single machine: simple rational graph records to exact optimal rooted
cut solution, indexed by the original edge and vertex order. -/
theorem solveLP_spec (p : Input) (h : Valid p) :
    ∃ (x : Fin (m p) → ℚ) (y : Fin (n p) → ℚ),
      solveLP p = (true,(List.ofFn x,List.ofFn y)) ∧
      Model.Feasible (typedGraph p h) (typedRoot p h) x y ∧
      ∀ x' y', Model.RealFeasible (typedGraph p h) (typedRoot p h) x' y' →
        (Model.lp (typedCost p) (typedPrize p) y x : ℝ) ≤ Model.realLP (typedCost p) (typedPrize p) y' x' := by
  unfold solveLP
  rw [lpTape_eq p h]
  simpa only [List.ofFn_eq_map] using
    (solveGraphPrimal_spec (typedGraph p h) (typedRoot p h) (typedCost p) (typedPrize p)
      Fin.val Fin.val (List.finRange (n p)) (List.finRange (m p)) Fin.val_injective Fin.val_injective
      (List.nodup_finRange _) (List.nodup_finRange _) List.mem_finRange List.mem_finRange
      (typedCost_nonneg p h) (typedPrize_nonneg p h))

#print axioms lpTape_time
#print axioms solveLP_time
#print axioms solveLP_spec

end PCTSP.RuntimeInputV9
