module

public import PCTSP.RuntimePipelineTimeV9
public import PCTSP.RuntimeGraphOpsSpecV9
public import PCTSP.TwoBudgets

@[expose] public section

/-!
Native two-budget candidate, independently of the external strengthened
metric-TSP rounding algorithm. The threshold is chosen once (η=ε/2)
and used for both the first growth budget and the scaled high-vertex
metric instance. No claim is made here that the strengthened metric
rounder itself has a certified machine implementation.
-/
namespace PCTSP.RuntimeStrictBudget
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
abbrev Input := RuntimeInputV9.Input
abbrev inputEnc := RuntimeInputV9.inputEnc
abbrev Primal := RuntimeInputV9.Primal
abbrev primalEnc := RuntimeInputV9.primalEnc

def budgetTape (η : ℚ) (π y : List ℚ) : List ℚ :=
  ratZip (fun p => if 1-η ≤ p.2 then 3*p.1/8 else (3+η)*p.1/(8*(1+η))) π y

theorem budgetTape_time (η : ℚ) : ComputableInPolyTime
    (fun p : List ℚ × List ℚ => budgetTape η p.1 p.2) ratPairEnc ratListEnc := by
  apply ratZip_time
  let p := fst encRat encRat
  let y := snd encRat encRat
  exact ((rat_le' (const (1-η)) y).ite
    (rat_div' (rat_mul' (const 3) p) (const 8))
    (rat_div' (rat_mul' (const (3+η)) p) (const (8*(1+η))))).of_enc_eq
      fun _ => by simp

theorem budgetTape_spec {V : Type} {n : ℕ} (v : V ≃ Fin n) (η : ℚ)
    (π y : V → ℚ) :
    budgetTape η (values v π) (values v y) = values v (TwoBudgets.budget η y π) :=
  ratZip_values v _ _ _

def highMask (η : ℚ) (ys : List ℚ) : Mask :=
  ys.map fun q => decide (1-η ≤ q)

theorem highMask_time (η : ℚ) : ComputableInPolyTime (highMask η) ratListEnc maskEnc :=
  map (rat_le' (const (1-η)) id')

theorem highMask_spec {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (v : V ≃ Fin n) (η : ℚ) (y : V → ℚ) :
    highMask η (values v y) = mask v (Transfer.high η y) := by
  unfold highMask values RuntimeActiveData.costList mask
  rw [List.map_ofFn]
  congr 1
  funext i
  simp [Transfer.high,Function.comp_def]

def scaled (η : ℚ) (xs : List ℚ) : List ℚ :=
  xs.map fun q => q/(1-η)

theorem scaled_time (η : ℚ) : ComputableInPolyTime (scaled η) ratListEnc ratListEnc :=
  map (rat_div' id' (const (1-η)))

theorem scaled_spec {E : Type} {m : ℕ} (k : E ≃ Fin m) (η : ℚ) (x : E → ℚ) :
    scaled η (values k x) = values k (Transfer.scale η x) := by
  unfold scaled values RuntimeActiveData.costList Transfer.scale
  rw [List.map_ofFn]
  rfl

/-- Alternative first budget, starting from the actual LP tape. -/
def givenPrimal (η : ℚ) (p : Input × Primal) : RuntimePreprocess.PreparedInput :=
  (p.1,(p.2,budgetTape η (RuntimeInputV9.prizes p.1) p.2.2.2))

theorem givenPrimal_time (η : ℚ) : ComputableInPolyTime (givenPrimal η)
    (encProd inputEnc primalEnc) RuntimePreprocess.preparedEnc :=
  (fst _ _).prod ((snd _ _).prod ((budgetTape_time η).comp
    ((RuntimeInputV9.prizes_time.comp (fst _ _)).prod (snd _ _).snd'.snd')))

def strictInput (η : ℚ) (p : Input) : RuntimePreprocess.PreparedInput :=
  givenPrimal η (p,RuntimeInputV9.solveLP p)

theorem strictInput_time (η : ℚ) :
    ComputableInPolyTime (strictInput η) inputEnc RuntimePreprocess.preparedEnc :=
  (givenPrimal_time η).comp (id'.prod RuntimeInputV9.solveLP_time)

def preprocess (η : ℚ) (p : Input) : RuntimePreprocess.Output :=
  RuntimePreprocess.prepareWith RuntimeGrowthTape.full RuntimeSupplement.supplement (strictInput η p)

theorem preprocess_time (η : ℚ) :
    ComputableInPolyTime (preprocess η) inputEnc RuntimePreprocess.outputEnc :=
  (RuntimePreprocess.prepareWith_time RuntimeGrowthTape.full_time RuntimeSupplement.supplement_time
    RuntimeGrowthTape.load_time).comp (strictInput_time η)

/-- Actual PCTSP candidate of the strict-approximation transfer. -/
def run (K : RuntimeJoinInput.KBound) (η : ℚ) : Input → RuntimePipeline.Output :=
  RuntimePipeline.runWith K (preprocess η)

theorem run_time (K : RuntimeJoinInput.KBound) (η : ℚ) :
    ComputableInPolyTime (run K η) inputEnc RuntimePipeline.outputEnc :=
  RuntimePipeline.runWith_time K (preprocess_time η)

/-- Input to a strengthened metric rounder: the original weighted graph,
the high-vertex mask, and the scaled feasible cut vector (with LP flag). -/
abbrev MetricInput := Bool × (Input × (Mask × List ℚ))
abbrev metricEnc := encProd encBool (encProd inputEnc (encProd maskEnc ratListEnc))

def metricInput (η : ℚ) (p : Input × Primal) : MetricInput :=
  (p.2.1,(p.1,(highMask η p.2.2.2,scaled η p.2.2.1)))

theorem metricInput_time (η : ℚ) :
    ComputableInPolyTime (metricInput η) (encProd inputEnc primalEnc) metricEnc :=
  (snd _ _).fst'.prod ((fst _ _).prod
    (((highMask_time η).comp (snd _ _).snd'.snd').prod
      ((scaled_time η).comp (snd _ _).snd'.fst')))

def metricTape (η : ℚ) (p : Input) : MetricInput :=
  metricInput η (p,RuntimeInputV9.solveLP p)

theorem metricTape_time (η : ℚ) :
    ComputableInPolyTime (metricTape η) inputEnc metricEnc :=
  (metricInput_time η).comp (id'.prod RuntimeInputV9.solveLP_time)

#print axioms budgetTape_spec
#print axioms highMask_spec
#print axioms scaled_spec
#print axioms run_time
#print axioms metricTape_time

end PCTSP.RuntimeStrictBudget
