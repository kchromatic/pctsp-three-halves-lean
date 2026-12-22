module

public import PCTSP.RuntimePreprocessScanV9
public import PCTSP.RuntimePipelineComparatorV9
public import PCTSP.RuntimeStrictSpecV9

@[expose] public section

namespace PCTSP.RuntimePipeline
open Finset Model Model.PointwiseV7 WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Turing.MultiTapeTM
set_option maxHeartbeats 1500000

/-- The actual raw output encodes a rooted closed route, compared to every
feasible real rooted cut LP point and every feasible integral walk. -/
def Correct (p : RuntimeInputV9.Input) (h : RuntimeInputV9.Valid p)
    (q : Output) (ρ : ℚ) : Prop :=
  let g := RuntimeInputV9.typedGraph p h
  let r := RuntimeInputV9.typedRoot p h
  let c := RuntimeInputV9.typedCost p
  let π := RuntimeInputV9.typedPrize p
  ∃ (W : Finset (Fin (RuntimeInputV9.n p))) (n : Fin (RuntimeInputV9.m p) → ℕ)
      (route : ExecutableEulerV8.Route (Fin (RuntimeInputV9.n p)) (Fin (RuntimeInputV9.m p))),
    RuntimeStrictBudget.RouteOutput p h q W n route ∧ Walk g r r W n ∧
    (∀ x' y', RealFeasible g r x' y' → (value c π W n : ℝ) ≤ (ρ : ℝ) * realLP c π y' x') ∧
    (∀ W' n', Walk g r r W' n' → value c π W n ≤ ρ * value c π W' n')

variable (p : RuntimeInputV9.Input) (h : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "c" => RuntimeInputV9.typedCost p
local notation "π" => RuntimeInputV9.typedPrize p
local notation "v" => Equiv.refl V
local notation "k" => Equiv.refl E

/-- Comparison from the actual output and the optimum rational LP. -/
theorem correct_of_optimal {q : Output} {ρ : ℚ} (hρ : 0 ≤ ρ)
    {x : E → ℚ} {y : V → ℚ}
    (hopt : ∀ x' y', RealFeasible g r x' y' → (lp c π y x : ℝ) ≤ realLP c π y' x')
    {W : Finset V} {n : E → ℕ} {route : ExecutableEulerV8.Route V E}
    (hout : RuntimeStrictBudget.RouteOutput p h q W n route)
    (hb : value c π W n ≤ ρ * lp c π y x) : Correct p h q ρ := by
  have hw := hout.walk p h
  have hr : ∀ x' y', RealFeasible g r x' y' → (value c π W n : ℝ) ≤ (ρ : ℝ) * realLP c π y' x' := by
    intro x' y' hf
    calc
      (value c π W n : ℝ) ≤ (ρ : ℝ) * (lp c π y x : ℝ) := by exact_mod_cast hb
      _ ≤ _ := mul_le_mul_of_nonneg_left (hopt x' y' hf) (by exact_mod_cast hρ)
  refine ⟨W,n,route,hout,hw,hr,?_⟩
  intro W' n' hw'
  have h' := hr _ _ (NativeAssemblyV8.walk_real_feasible g r W' n' hw')
  rw [NativeAssemblyV8.walk_real_value] at h'
  exact_mod_cast h'

/-- Actual three-halves pipeline: no preprocess, growth, join, scan,
LP or direction-finding correctness premises remain. -/
theorem run_spec (kernel : RuntimeJoinInput.KBound) (conn : Connected g) :
    Correct p h (run kernel p) (3/2) := by
  obtain ⟨x,y,hxy,hopt,K,T,B,tree,q,d,u,hmatch,heq,hr,hn,hfr,hpt,hu,ho,h₁⟩ :=
    RuntimePreprocess.preprocess_correct_aux p h conn
  have hscan := RuntimePreprocess.second_scan g v k («r» := r) (B := B) q d hmatch
  obtain ⟨a,route,hraw,hvalid,hclosed,hvis,hcounts,hlen,hwalk,hb,hreal,hw⟩ :=
    finish_prepared_comparator g v k kernel tree d _ _ _ _ hr hn hfr hpt hscan hxy hu ho h₁
      (RuntimeInputV9.typedPrize_nonneg p h) hopt
  have hrun : run kernel p = (true,(mask v a.W,(RuntimeEuler.packN k a.output,RuntimeEuler.packRoute v k route))) := by
    unfold run runWith
    rw [heq]
    exact hraw
  exact ⟨a.W,a.output,route,⟨hrun,hvalid,hclosed,hvis,hcounts⟩,hwalk,
    by simpa using hreal,hw⟩

/-- The SAME uniform machine satisfies both the polynomial bit-time
certificate and the LP-relative approximation specification, on every
valid connected rational labelled graph. -/
theorem uniform_three_halves : ∃ K : RuntimeJoinInput.KBound,
    ComputableInPolyTime (run K) RuntimeInputV9.inputEnc outputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        Correct p h (run K p) (3/2) := by
  obtain ⟨K,ht⟩ := uniform_time
  exact ⟨K,ht,fun p h => run_spec p h K⟩

#print axioms run_spec
#print axioms uniform_three_halves
end PCTSP.RuntimePipeline
