module

public import PCTSP.EdgeUniform
public import PCTSP.TransferV6

@[expose] public section

/-! Large prizes recover ordinary metric TSP from PCTSP, including the
LP-relative comparison and simple-cycle witness. The bound B can be
the cost of a doubled spanning tree; we also give a doubled star to
provide an explicit full-walk bound without assuming a tree algorithm. -/
namespace PCTSP.ReverseTransfer
open Finset Model
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
set_option maxHeartbeats 1500000

/-- A nonnegative full-walk upper bound and penalties greater than twice
that bound force any 2-approximate solution to visit every vertex. -/
theorem visits_all {g : Graph V E} {r : V} {c : E → ℚ} {π : V → ℚ}
    {W : Finset V} {n : E → ℕ} {B ρ : ℚ}
    (hw : Walk g r r W n) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (hbig : ∀ v, v ≠ r → 2*B < π v) (hB : 0 ≤ B) (hρ : ρ ≤ 2)
    (hb : value c π W n ≤ ρ * B) : W = univ := by
  by_contra hn
  have H : ∃ v, v ∉ W := by
    by_contra H
    exact hn (eq_univ_iff_forall.mpr (by push_neg at H; exact H))
  obtain ⟨v,hv⟩ := H
  have hvr : v ≠ r := fun h => hv (h ▸ hw.start)
  have hc' : 0 ≤ cost c (counts n) := sum_nonneg fun e _ => mul_nonneg (hc e) (Nat.cast_nonneg _)
  have hs : π v ≤ ∑ j : V, if j ∈ W then 0 else π j := by
    have H := single_le_sum (f := fun j : V => if j ∈ W then 0 else π j)
      (fun j _ => by split <;> first | exact le_rfl | exact hp j) (mem_univ v)
    simpa [hv] using H
  have hbound := mul_le_mul_of_nonneg_right hρ hB
  unfold value at hb
  linarith only [hb,hbound,hbig v hvr,hc',hs]

/-- Every subtour comparator extends to the rooted LP by setting all
heights to one, with no penalty term. -/
theorem subtour_feasible (r : V) {q : V × V → ℚ}
    (hq : Split.Subtour (univ : Finset V) q) :
    Feasible (pairs V) r q (fun _ => 1) := by
  refine ⟨hq.nn,fun _ => by norm_num,fun _ => le_rfl,rfl,?_⟩
  intro S hs v hv
  have H := hq.cuts S ⟨⟨v,mem_univ _,hv⟩,⟨r,mem_univ _,hs⟩⟩
  have he : Split.cap q S = mass q ((pairs V).cut S) := by
    unfold Split.cap mass Graph.cut
    rw [sum_filter]
    apply sum_congr rfl
    rintro ⟨a,b⟩ _
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [Split.sep,pairs,ha,hb]
  simpa [he] using H

theorem subtour_value (d : V → V → ℚ) (π : V → ℚ) (q : V × V → ℚ) :
    lp (pairCost d) π (fun _ => 1) q = Split.length d q := by
  simp [lp,cost,pairCost,Split.length,mul_comm]

/-- Doubling the star rooted at r supplies an explicit upper bound on the
full-walk optimum; the doubled MST may be used instead. -/
theorem star_walk (d : V → V → ℚ) (hm : Split.Metric d) (r : V) :
    ∃ n, Walk (pairs V) r r univ n ∧ Ordered.travel d n ≤ 2 * ∑ v : V, d r v := by
  have H (S : Finset V) :
      ∃ n, Walk (pairs V) r r (insert r S) n ∧ Ordered.travel d n ≤ 2 * ∑ v ∈ S, d r v := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simpa using Walk.stay (g := pairs V) r,by simp [Ordered.travel,cost,counts]⟩
    | @insert v S hv ih =>
      obtain ⟨n,hw,hb⟩ := ih
      have h₁ : Walk (pairs V) r v {r,v} (unitEdge (r,v)) := Walk.one (Or.inl ⟨rfl,rfl⟩)
      have h₂ : Walk (pairs V) v r {v,r} (unitEdge (v,r)) := Walk.one (Or.inl ⟨rfl,rfl⟩)
      have h₃ := (h₁.append h₂).append hw
      have he : ({r,v} : Finset V) ∪ {v,r} ∪ insert r S = insert r (insert v S) := by
        ext u; simp
      rw [he] at h₃
      refine ⟨_,h₃,?_⟩
      rw [Ordered.travel_add,Ordered.travel_add,Ordered.travel_unit,Ordered.travel_unit,
        sum_insert hv,hm.symm v r]
      linarith
  obtain ⟨n,hw,hb⟩ := H univ
  exact ⟨n,by simpa using hw,hb⟩

/-- Sharp form of the reverse reduction: one prize-collecting output
compared with every rooted LP point yields one simple Hamiltonian cycle
compared with every subtour LP point. It also compares with every full
closed walk at the same ratio. A valid large-prize input ensures that
shortcutting deletes no city. -/
theorem reduce {d : V → V → ℚ} (hm : Split.Metric d) (r : V) {ρ B : ℚ}
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2) (hB : 0 ≤ B)
    {m : V × V → ℕ} (hmfull : Walk (pairs V) r r univ m) (hmB : Ordered.travel d m ≤ B)
    {π : V → ℚ} (hp : ∀ v, 0 ≤ π v) (hbig : ∀ v, v ≠ r → 2*B < π v)
    {W : Finset V} {n : V × V → ℕ} (hw : Walk (pairs V) r r W n)
    (hb : ∀ x y, Feasible (pairs V) r x y → value (pairCost d) π W n ≤ ρ * lp (pairCost d) π y x) :
    ∃ k, Ordered.Simple r [] univ k ∧
      (∀ q, Split.Subtour (univ : Finset V) q → Ordered.travel d k ≤ ρ * Split.length d q) ∧
      (∀ i, Walk (pairs V) r r univ i → Ordered.travel d k ≤ ρ * Ordered.travel d i) := by
  have H := hb _ _ hmfull.tour.feasible
  rw [lp_value] at H
  have He : value (pairCost d) π univ m = Ordered.travel d m := by simp [value,Ordered.travel]
  rw [He] at H
  have hW := visits_all hw (fun e => hm.nonneg e.1 e.2) hp hbig hB hρ'
    (H.trans (mul_le_mul_of_nonneg_left hmB hρ))
  subst W
  obtain ⟨xs,ht,hv⟩ := Ordered.trace hw
  have hvia : Ordered.Via (pairs V) r r [] univ n := ⟨xs,ht,List.nil_sublist _,hv⟩
  obtain ⟨k,hs,hcost⟩ := Ordered.simplify hm (req := []) (by simp : (r::[]).Nodup)
    (Ordered.exact_reduction.mp hvia)
  refine ⟨k,hs,?_,?_⟩
  · intro q hq
    have H := hb _ _ (subtour_feasible r hq)
    rw [subtour_value] at H
    exact hcost.trans (by simpa [value,Ordered.travel] using H)
  · intro i hi
    have H := hb _ _ hi.tour.feasible
    rw [lp_value] at H
    exact hcost.trans (by simpa [value,Ordered.travel] using H)

/-- Uniform vertex-prize LP-relative rounding implies uniform ordinary
metric Hamiltonian rounding at precisely the same factor. -/
theorem from_vertex {ρ : ℚ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2) (ha : Edges.UniformVertex ρ)
    (d : V → V → ℚ) (hm : Split.Metric d) (r : V) :
    ∃ k, Ordered.Simple r [] univ k ∧
      (∀ q, Split.Subtour (univ : Finset V) q → Ordered.travel d k ≤ ρ * Split.length d q) ∧
      (∀ i, Walk (pairs V) r r univ i → Ordered.travel d k ≤ ρ * Ordered.travel d i) := by
  obtain ⟨m,hmfull,hmB⟩ := star_walk d hm r
  let B : ℚ := 2 * ∑ v : V, d r v
  have hB : 0 ≤ B := by exact mul_nonneg (by norm_num) (sum_nonneg fun v _ => hm.nonneg r v)
  let π : V → ℚ := fun v => if v = r then 0 else 2*B+1
  have hp : ∀ v, 0 ≤ π v := by intro v; unfold π; split <;> linarith
  have hbig : ∀ v, v ≠ r → 2*B < π v := by intro v hv; simp [π,hv]
  obtain ⟨W,n,ht,hb⟩ := ha V (V × V) (pairs V) r (pairCost d) π (fun e => hm.nonneg e.1 e.2) hp
  exact reduce hm r hρ hρ' hB hmfull hmB hp hbig ht.euler hb

/-- Expressed in the exact ordinary metric TSP hypothesis used by the
strict transfer in the other direction. -/
theorem all_city_from_vertex {ε : ℚ} (hρ : 0 ≤ 3/2-ε) (hρ' : 3/2-ε ≤ 2)
    (ha : Edges.UniformVertex (3/2-ε)) : TransferV6.AllCityTour ε := by
  intro A _ _ d hm _ _ q hq r
  obtain ⟨k,hs,hbound,_⟩ := from_vertex hρ hρ' ha d hm r
  exact ⟨k,hs,hbound q hq⟩

#print axioms visits_all
#print axioms subtour_feasible
#print axioms from_vertex
#print axioms all_city_from_vertex
end PCTSP.ReverseTransfer
