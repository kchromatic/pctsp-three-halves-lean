module

public import PCTSP.RuntimeMetricOutputSpecV10

@[expose] public section

/-! Native small terminal cases and the remaining ordinary metric solver
interface. The solver receives only the ordinary positive metric table:
its LP-relative guarantee ranges over all subtour comparators, so no
algorithm for splitting a fractional original-graph point is needed. -/
namespace PCTSP.RuntimeMetricOutput
open Turing.MultiTapeTM ComputableInPolyTime Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 1500000

abbrev MetricTape := List ℕ × List (List ℚ)
abbrev metricTapeEnc := encProd cityEnc (encList (encList encRat))
abbrev OrdinarySolver := MetricTape → Cities

/-- Canonical ordinary positive metric matrix on the supplied labels. -/
def packMetric {N : ℕ} (as : List (Fin N)) (d : Fin N → Fin N → ℚ) : MetricTape :=
  (as.map Fin.val,as.map fun a => as.map (d a))

/-- The only ordinary TSP assumption needed for this interface. The input
is a complete strict metric on at least three cities listed without
repetition, with the depot first. Its output is a closed list of arrivals
in the supplied labels, comparing to every subtour solution. There are
no graph-lifting or fractional terminal-splitting premises here. -/
def OrdinaryCorrect (ε : ℚ) (solve : OrdinarySolver) : Prop :=
  ∀ (N : ℕ) (as : List (Fin N)) (r : Fin N) (d : Fin N → Fin N → ℚ),
    as.Nodup → as.head? = some r → 2 < as.length → Split.Metric d →
    (∀ a ∈ as, ∀ b ∈ as, a ≠ b → 0 < d a b) →
    ∃ bs : List (Fin N), solve (packMetric as d) = bs.map Fin.val ∧
      lastCity r bs = r ∧ (∀ b ∈ bs, b ∈ as) ∧ (∀ a ∈ as, a ∈ r::bs) ∧
      ∀ q, Split.Subtour as.toFinset q → metricTravel d r bs ≤ (3/2-ε)*Split.length d q

/-- Handle one and two cities directly; only a genuine positive metric
on at least three representatives is sent to the ordinary solver. -/
def chooseCities (solve : OrdinarySolver) (q : MetricTape) : Cities :=
  if q.1.length ≤ 1 then [] else if q.1.length = 2 then [q.1.getD 1 0,q.1.getD 0 0] else solve q

theorem chooseCities_time {solve : OrdinarySolver}
    (hs : ComputableInPolyTime solve metricTapeEnc cityEnc) :
    ComputableInPolyTime (chooseCities solve) metricTapeEnc cityEnc := by
  let x := id' (encIn := metricTapeEnc)
  have n := length_list' x.fst'
  have a := listGetDWithInput x.fst' (const 1) 0
  have b := listGetDWithInput x.fst' (const 0) 0
  have l := (ComputableInPolyTime.cons encUnary).comp (a.prod ((ComputableInPolyTime.cons encUnary).comp (b.prod (const []))))
  exact (unary_le' n (const 1)).ite_decide (const []) ((n.decide_eq' (const 2)).ite_decide l hs)

/-- In a two-city subtour relaxation every unit of mass is across the
unique pair of cities; its length is twice their distance. -/
theorem two_length {N : ℕ} {a b : Fin N} (h : a ≠ b) (d : Fin N → Fin N → ℚ)
    (hm : Split.Metric d) (q : Fin N × Fin N → ℚ)
    (hq : Split.Subtour {a,b} q) : Split.length d q = 2 * d a b := by
  rw [← hq.degree a (by simp),Split.cap,sum_mul]
  refine sum_congr rfl ?_
  rintro ⟨u,v⟩ _
  rcases (hq.nn (u,v)).eq_or_lt with hz | hp
  · simp [← hz]
  obtain ⟨hu,hv,hne⟩ := hq.supp u v hp
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> subst u <;> subst v
  · exact (hne rfl).elim
  · simp [Split.sep,Ne.symm h]
  · simp [Split.sep,Ne.symm h,hm.symm b a]
  · exact (hne rfl).elim

/-- Native choice of ordinary arrivals, including the trivial small cases,
retains the LP-relative bound and covers every representative. -/
theorem chooseCities_spec {ε : ℚ} {solve : OrdinarySolver}
    (hs : OrdinaryCorrect ε solve) (hε : ε ≤ 1/2)
    {N : ℕ} (as : List (Fin N)) (r : Fin N) (d : Fin N → Fin N → ℚ)
    (hn : as.Nodup) (hr : as.head? = some r) (hm : Split.Metric d)
    (hpos : ∀ a ∈ as, ∀ b ∈ as, a ≠ b → 0 < d a b) :
    ∃ bs : List (Fin N), chooseCities solve (packMetric as d) = bs.map Fin.val ∧
      lastCity r bs = r ∧ (∀ b ∈ bs, b ∈ as) ∧ (∀ a ∈ as, a ∈ r::bs) ∧
      ∀ q, Split.Subtour as.toFinset q → metricTravel d r bs ≤ (3/2-ε)*Split.length d q := by
  cases as with
  | nil => simp at hr
  | cons a as =>
    have he : a = r := Option.some.inj hr
    subst a
    cases as with
    | nil =>
      refine ⟨[],by simp [chooseCities,packMetric],rfl,by simp,by simp,?_⟩
      intro q hq
      have hq' : 0 ≤ Split.length d q := sum_nonneg fun e _ => mul_nonneg (hq.nn e) (hm.nonneg _ _)
      simpa [metricTravel] using mul_nonneg (show 0 ≤ 3/2-ε by linarith) hq'
    | cons b tail =>
      cases tail with
      | nil =>
        have hne : r ≠ b := by simpa using hn
        refine ⟨[b,r],by simp [chooseCities,packMetric],rfl,?_,?_,?_⟩
        · intro a ha
          simpa [or_comm] using ha
        · intro a ha
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha ⊢
          exact ha.elim Or.inl (fun h => Or.inr (Or.inl h))
        · intro q hq
          have hh : ([r,b] : List (Fin N)).toFinset = {r,b} := by simp
          rw [hh] at hq
          rw [two_length hne d hm q hq]
          simp only [metricTravel,hm.symm b r,add_zero]
          have hnn := hm.nonneg r b
          have hfac : 1 ≤ 3/2-ε := by linarith
          calc
            d r b + d r b = 1*(2*d r b) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hfac (by positivity)
      | cons a tail =>
        obtain ⟨bs,he,hcl,hmem,hcov,hb⟩ := hs N (r::b::a::tail) r d hn hr (by simp) hm hpos
        refine ⟨bs,?_,hcl,hmem,hcov,hb⟩
        simpa [chooseCities,packMetric] using he

/-- Native ordinary solver comparison to a cut LP point on the original
graph. The metric table needs only the representatives; the existing
splitting theorem provides a mathematical comparator, not an algorithmic
oracle or a computed witness. -/
theorem cities_bound {ε : ℚ} {solve : OrdinarySolver}
    (hs : OrdinaryCorrect ε solve) (hε : ε ≤ 1/2)
    (p : Input) (hp : RuntimeInputV9.Valid p)
    (as : List (Fin (RuntimeInputV9.n p))) (H : Finset (Fin (RuntimeInputV9.n p)))
    (d : Fin (RuntimeInputV9.n p) → Fin (RuntimeInputV9.n p) → ℚ)
    (z : Fin (RuntimeInputV9.m p) → ℚ)
    (hn : as.Nodup) (hr : as.head? = some (RuntimeInputV9.typedRoot p hp))
    (hsub : as.toFinset ⊆ H) (hm : Split.Metric d)
    (hpos : ∀ a ∈ as, ∀ b ∈ as, a ≠ b → 0 < d a b)
    (hd : ∀ e, d ((RuntimeInputV9.typedGraph p hp).a e) ((RuntimeInputV9.typedGraph p hp).b e) ≤ RuntimeInputV9.typedCost p e)
    (hz : ∀ e, 0 ≤ z e) (hw : Transfer.TerminalCuts (RuntimeInputV9.typedGraph p hp) H z) :
    ∃ bs : List (Fin (RuntimeInputV9.n p)), chooseCities solve (packMetric as d) = bs.map Fin.val ∧
      lastCity (RuntimeInputV9.typedRoot p hp) bs = RuntimeInputV9.typedRoot p hp ∧
      (∀ a ∈ as, a ∈ RuntimeInputV9.typedRoot p hp::bs) ∧
      metricTravel d (RuntimeInputV9.typedRoot p hp) bs ≤ (3/2-ε)*cost (RuntimeInputV9.typedCost p) z := by
  by_cases hcard : 1 < as.toFinset.card
  · have hcut : Transfer.TerminalCuts (RuntimeInputV9.typedGraph p hp) as.toFinset z :=
      fun S v w hv hh hv' hh' => hw S v w (hsub hv) (hsub hh) hv' hh'
    obtain ⟨q,hq,hql⟩ := Split.metric_reduction hm hd hz hcut hcard
    obtain ⟨bs,hb,hcl,_,hcov,hcost⟩ := chooseCities_spec hs hε as (RuntimeInputV9.typedRoot p hp) d hn hr hm hpos
    exact ⟨bs,hb,hcl,hcov,(hcost q hq).trans (mul_le_mul_of_nonneg_left hql (by linarith))⟩
  · have hls : as.length ≤ 1 := by rw [← List.toFinset_card_of_nodup hn]; omega
    have hes : as = [RuntimeInputV9.typedRoot p hp] := by
      cases as with
      | nil => simp at hr
      | cons a as =>
        cases as with
        | nil => simpa using hr
        | cons b bs => simp at hls
    subst as
    refine ⟨[],by simp [chooseCities,packMetric],rfl,by simp,?_⟩
    unfold metricTravel
    apply mul_nonneg (show 0 ≤ 3/2-ε by linarith)
    exact sum_nonneg fun e _ => mul_nonneg (RuntimeInputV9.typedCost_nonneg p hp e) (hz e)

#print axioms chooseCities_time
#print axioms cities_bound
end PCTSP.RuntimeMetricOutput
