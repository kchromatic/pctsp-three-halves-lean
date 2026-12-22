module

public import PCTSP.RuntimePipelineCorrectV9
public import PCTSP.Ordered

@[expose] public section

/-! Corollary of native rooted-walk correctness on pair-labelled complete
metrics. The shortcut is a proved postprocessing existence result; this
file does not give a multitape runtime certificate for the shortcut. -/
namespace PCTSP.RuntimeMetricTour
open Finset Model
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

section Relabel
variable {V A B : Type} [DecidableEq V] [DecidableEq A] [DecidableEq B]
variable {g₁ : Graph V A} {g₂ : Graph V B} (e : A ≃ B)
variable (ha : ∀ a, g₂.a (e a) = g₁.a a) (hb : ∀ a, g₂.b (e a) = g₁.b a)

def relabel (n : A → ℕ) : B → ℕ := fun b => n (e.symm b)

include ha hb in
theorem walk_relabel {r s : V} {W : Finset V} {n : A → ℕ} (p : Walk g₁ r s W n) :
    Walk g₂ r s W (relabel e n) := by
  induction p with
  | stay v => exact Walk.stay v
  | @step v u w a D n adj tail ih =>
    have h : Adj g₂ (e a) v u := by
      simpa only [Adj,ha,hb] using adj
    have he : relabel e (unitEdge a+n) = unitEdge (e a)+relabel e n := by
      funext b
      obtain ⟨a',rfl⟩ := e.surjective b
      simp [relabel,unitEdge]
    rw [he]
    exact Walk.step h ih

variable [Fintype V] [Fintype A] [Fintype B]

theorem value_relabel (c₁ : A → ℚ) (c₂ : B → ℚ) (π : V → ℚ)
    (hc : ∀ a, c₂ (e a) = c₁ a) (W : Finset V) (n : A → ℕ) :
    value c₂ π W (relabel e n) = value c₁ π W n := by
  unfold value cost counts relabel
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ (fun a => by simp [hc])

end Relabel

variable (p : RuntimeInputV9.Input) (h : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "c" => RuntimeInputV9.typedCost p
local notation "π" => RuntimeInputV9.typedPrize p

/-- The input edge labels are bijectively identified with ordered pairs of
vertices (as in `Model.pairs`), with matching endpoints and distances. -/
structure PairMetric (d : V → V → ℚ) where
  lab : E ≃ (V × V)
  endsA : ∀ a, (lab a).1 = (g).a a
  endsB : ∀ a, (lab a).2 = (g).b a
  costs : ∀ a, pairCost d (lab a) = c a
  metric : Split.Metric d

theorem PairMetric.connected {d : V → V → ℚ} (hm : PairMetric p h d) : Connected g := by
  intro S hs hn
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ : ∃ b : V, b ∉ S := by
    by_contra hno
    push Not at hno
    exact hn (eq_univ_of_forall hno)
  let e := hm.lab.symm (a,b)
  have heA : (g).a e = a := by rw [← hm.endsA e]; simp [e]
  have heB : (g).b e = b := by rw [← hm.endsB e]; simp [e]
  exact ⟨e,by simp [Graph.cut,heA,heB,ha,hb]⟩

/-- An ordinary closed walk is a single path around the depot. -/
theorem walk_paths {W : Finset V} {n : V × V → ℕ}
    (w : Walk (pairs V) r r W n) : Ordered.Paths (pairs V) (Ordered.cycle r []) W n := by
  simpa [Ordered.cycle,Ordered.chain] using
    Ordered.Paths.cons (Or.inl w) (Ordered.Paths.nil : Ordered.Paths (pairs V) [] ∅ 0)

/-- Shortcut the actual successful output, retaining exactly its visits and
therefore its entire penalty vector. The resulting simple metric tour has
no larger objective, and is compared against every simple metric tour. -/
theorem shortcut_correct {d : V → V → ℚ} (hm : PairMetric p h d)
    {q : RuntimePipeline.Output} {ρ : ℚ} (hq : RuntimePipeline.Correct p h q ρ) :
    ∃ (W : Finset V) (n : E → ℕ) (route : ExecutableEulerV8.Route V E) (m : V × V → ℕ),
      RuntimeStrictBudget.RouteOutput p h q W n route ∧ Ordered.Simple r [] W m ∧
      value (pairCost d) π W m ≤ value c π W n ∧
      (∀ U j, Ordered.Simple r [] U j → value (pairCost d) π W m ≤ ρ * value (pairCost d) π U j) := by
  obtain ⟨W,n,route,hroute,hwalk,_,hbound⟩ := hq
  have hw : Walk (pairs V) r r W (relabel hm.lab n) :=
    walk_relabel hm.lab hm.endsA hm.endsB hwalk
  obtain ⟨m,hs,hcost⟩ := Ordered.simplify hm.metric (by simp : (r::([] : List V)).Nodup) (walk_paths p h hw)
  have he := value_relabel hm.lab c (pairCost d) π hm.costs W n
  have hshort : value (pairCost d) π W m ≤ value c π W n :=
    (Ordered.value_le_of_travel hcost π W).trans he.le
  refine ⟨W,n,route,m,hroute,hs,hshort,?_⟩
  intro U j hsimple
  have hw' : Walk (pairs V) r r U j := (Ordered.concatenate hsimple.paths).walk
  have ha : ∀ b : V × V, (g).a (hm.lab.symm b) = (pairs V).a b := by
    intro b
    rw [← hm.endsA (hm.lab.symm b),Equiv.apply_symm_apply]
    rfl
  have hb : ∀ b : V × V, (g).b (hm.lab.symm b) = (pairs V).b b := by
    intro b
    rw [← hm.endsB (hm.lab.symm b),Equiv.apply_symm_apply]
    rfl
  have hc : ∀ b : V × V, c (hm.lab.symm b) = pairCost d b := by
    intro b
    rw [← hm.costs (hm.lab.symm b),Equiv.apply_symm_apply]
  have ht := walk_relabel hm.lab.symm ha hb hw'
  have hval := value_relabel hm.lab.symm (pairCost d) c π hc U j
  exact hshort.trans ((hbound U _ ht).trans (by rw [hval]))

/-- The actual native 3/2 output has a simple metric shortcut with the
same visits and the 3/2 approximation guarantee. -/
theorem run_simple (kernel : RuntimeJoinInput.KBound) {d : V → V → ℚ} (hm : PairMetric p h d) :
    ∃ (W : Finset V) (n : E → ℕ) (route : ExecutableEulerV8.Route V E) (m : V × V → ℕ),
      RuntimeStrictBudget.RouteOutput p h (RuntimePipeline.run kernel p) W n route ∧
      Ordered.Simple r [] W m ∧ value (pairCost d) π W m ≤ value c π W n ∧
      (∀ U j, Ordered.Simple r [] U j → value (pairCost d) π W m ≤ (3/2) * value (pairCost d) π U j) :=
  shortcut_correct p h hm (RuntimePipeline.run_spec p h kernel (PairMetric.connected p h hm))

#print axioms run_simple
end PCTSP.RuntimeMetricTour
