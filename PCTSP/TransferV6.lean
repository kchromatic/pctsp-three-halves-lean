module

public import Mathlib.Data.Rat.Cast.Lemmas
public import PCTSP.StrictAssemblyV6
public import PCTSP.Ordered
public import PCTSP.Statement

@[expose] public section

/-!
# Section 8 of manuscript v6: external ordinary-TSP premise

The original development takes `MetricRounding V ε`, an assertion for
every padded subtour vector supported on a terminal subset H of V. We
instead expose an ordinary all-city hypothesis, by restricting to the
finite subtype H and lifting the returned walk through the inclusion.
This does not assume the TSP guarantee for Steiner terminals as an
additional premise. The below-3/2 metric TSP theorem remains external.
The statements are mathematical approximation bounds, not runtime
certificates.
-/

namespace PCTSP.TransferV6
open Finset Model

/-- All-city metric TSP estimate on positive finite metrics. The pair
labels are parallel undirected orientations, and `Subtour univ` includes
nonnegativity, degree two, zero diagonal and the subtour constraints.
A Hamiltonian tour in the usual model yields the required closed walk;
comparing with every subtour vector follows from a bound against the
subtour LP optimum. -/
def AllCity (ε : ℚ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A],
    ∀ d : A → A → ℚ, Split.Metric d →
    (∀ a b, a ≠ b → 0 < d a b) →
    2 < Fintype.card A →
    ∀ q : A × A → ℚ, Split.Subtour (univ : Finset A) q →
    ∀ r : A, ∃ n, Walk (pairs A) r r univ n ∧
      cost (pairCost d) (counts n) ≤ (3/2 - ε) * Split.length d q

/-- The same external premise with a simple Hamiltonian cycle witness,
rather than merely a walk covering all cities. -/
def AllCityTour (ε : ℚ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A],
    ∀ d : A → A → ℚ, Split.Metric d →
    (∀ a b, a ≠ b → 0 < d a b) →
    2 < Fintype.card A →
    ∀ q : A × A → ℚ, Split.Subtour (univ : Finset A) q →
    ∀ r : A, ∃ n, Ordered.Simple r [] univ n ∧
      cost (pairCost d) (counts n) ≤ (3/2 - ε) * Split.length d q

/-- In a metric the two witness formulations of the TSP estimate are
equivalent: a cycle is a walk; a walk is shortcut without increasing
length or deleting any visited city. -/
theorem all_city_tour_iff {ε : ℚ} : AllCityTour ε ↔ AllCity ε := by
  constructor
  · intro h A _ _ d hm hp hc q hq r
    obtain ⟨n,hs,hb⟩ := h A d hm hp hc q hq r
    obtain ⟨ys,ht,_,_,hv⟩ := hs
    have hw := ht.walk
    have he : Ordered.visited (r::ys) r = univ := by
      rw [← hv]
      ext v
      simp [Ordered.visited]
    exact ⟨n,he ▸ hw,hb⟩
  · intro h A _ _ d hm hp hc q hq r
    obtain ⟨n,hw,hb⟩ := h A d hm hp hc q hq r
    obtain ⟨xs,ht,hv⟩ := Ordered.trace hw
    have hvia : Ordered.Via (pairs A) r r [] univ n :=
      ⟨xs,ht,List.nil_sublist _,hv⟩
    obtain ⟨k,hs,hcost⟩ := Ordered.simplify hm (req := []) (by simp : (r::[]).Nodup)
      (Ordered.exact_reduction.mp hvia)
    exact ⟨k,hs,hcost.trans hb⟩

variable {V : Type} [Fintype V] [DecidableEq V]

private def pairEmbedding (H : Finset V) : (↥H × ↥H) ↪ V × V :=
  ⟨fun e => (e.1.val,e.2.val), by
    intro a b h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h))⟩

private def pairSet (H : Finset V) : Finset (V × V) :=
  univ.map (pairEmbedding H)

omit [Fintype V] [DecidableEq V] in
private theorem mem_pairSet (H : Finset V) (e : V × V) :
    e ∈ pairSet H ↔ e.1 ∈ H ∧ e.2 ∈ H := by
  constructor
  · intro h
    obtain ⟨a,_,he⟩ := mem_map.mp h
    rw [← he]
    exact ⟨a.1.property,a.2.property⟩
  · intro h
    exact mem_map.mpr ⟨(⟨e.1,h.1⟩,⟨e.2,h.2⟩),mem_univ _,Prod.ext rfl rfl⟩

omit [DecidableEq V] in
private theorem sum_restrict {R : Type} [AddCommMonoid R] (H : Finset V)
    (f : V × V → R) (hf : ∀ e, ¬ (e.1 ∈ H ∧ e.2 ∈ H) → f e = 0) :
    (∑ e : ↥H × ↥H, f (e.1.val,e.2.val)) = ∑ e : V × V, f e := by
  calc
    _ = ∑ e ∈ pairSet H, f e := by
      rw [pairSet,sum_map]
      rfl
    _ = _ := sum_subset (subset_univ _) fun e _ h =>
      hf e (fun he => h ((mem_pairSet H e).mpr he))

omit [Fintype V] in
private theorem mem_lift {H : Finset V} (S : Finset ↥H) (a : ↥H) :
    a.val ∈ S.image Subtype.val ↔ a ∈ S := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := mem_image.mp h
    exact (Subtype.ext he : b = a) ▸ hb
  · intro h
    exact mem_image.mpr ⟨a,h,rfl⟩

omit [Fintype V] in
private theorem lift_univ (H : Finset V) :
    (univ : Finset ↥H).image Subtype.val = H := by
  ext a
  constructor
  · intro h
    obtain ⟨b,_,he⟩ := mem_image.mp h
    exact he ▸ b.property
  · intro h
    exact mem_image.mpr ⟨⟨a,h⟩,mem_univ _,rfl⟩

private theorem q_zero {H : Finset V} {q : V × V → ℚ}
    (hq : Split.Subtour H q) (e : V × V)
    (he : ¬ (e.1 ∈ H ∧ e.2 ∈ H)) : q e = 0 := by
  apply le_antisymm _ (hq.nn e)
  by_contra! h
  have hh := hq.supp e.1 e.2 h
  exact he ⟨hh.1, hh.2.1⟩

def restrictQ (H : Finset V) (q : V × V → ℚ) (e : ↥H × ↥H) :=
  q (e.1.val,e.2.val)

private theorem cap_restrict {H : Finset V} {q : V × V → ℚ}
    (hq : Split.Subtour H q) (S : Finset ↥H) :
    Split.cap (restrictQ H q) S = Split.cap q (S.image Subtype.val) := by
  unfold Split.cap restrictQ
  calc
    _ = ∑ e : ↥H × ↥H, q (e.1.val,e.2.val) *
        Split.sep (S.image Subtype.val) e.1.val e.2.val := by
      apply sum_congr rfl
      intro e _
      simp only [Split.sep, mem_lift]
    _ = _ := sum_restrict H
      (fun e => q e * Split.sep (S.image Subtype.val) e.1 e.2)
      (fun e h => by rw [q_zero hq e h,zero_mul])

theorem length_restrict {H : Finset V} {q : V × V → ℚ}
    (hq : Split.Subtour H q) (d : V → V → ℚ) :
    Split.length (fun a b : ↥H => d a.val b.val) (restrictQ H q) =
      Split.length d q := by
  unfold Split.length restrictQ
  exact sum_restrict H (fun e => q e * d e.1 e.2)
    (fun e h => by rw [q_zero hq e h,zero_mul])

theorem subtour_restrict {H : Finset V} {q : V × V → ℚ}
    (hq : Split.Subtour H q) :
    Split.Subtour (univ : Finset ↥H) (restrictQ H q) := by
  refine ⟨⟨fun e => hq.nn (e.1.val,e.2.val),?_⟩,?_,?_⟩
  · intro S hs
    obtain ⟨⟨a,_,ha⟩,⟨b,_,hb⟩⟩ := hs
    rw [cap_restrict hq S]
    exact hq.cuts _ ⟨⟨a.val,a.property,(mem_lift S a).mpr ha⟩,
      ⟨b.val,b.property,fun h => hb ((mem_lift S b).mp h)⟩⟩
  · intro a b hp
    exact ⟨mem_univ _,mem_univ _,fun he =>
      (hq.supp a.val b.val hp).2.2 (congrArg Subtype.val he)⟩
  · intro a _
    rw [cap_restrict hq]
    simpa using hq.degree a.val a.property

private theorem lift_walk {H : Finset V} {a b : ↥H}
    {U : Finset ↥H} {n : ↥H × ↥H → ℕ} (d : V → V → ℚ)
    (h : Walk (pairs ↥H) a b U n) :
    ∃ m, Walk (pairs V) a.val b.val (U.image Subtype.val) m ∧
      Ordered.travel d m = Ordered.travel (fun a b : ↥H => d a.val b.val) n := by
  induction h with
  | stay v =>
    exact ⟨0,by simpa using (Walk.stay (g := pairs V) v.val),
      by simp [Ordered.travel,cost,counts]⟩
  | @step v u w e D k h _ ih =>
    obtain ⟨m,hm,he⟩ := ih
    let i := (e.1.val,e.2.val)
    have had : Adj (pairs V) i v.val u.val := by
      rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact .inl ⟨congrArg Subtype.val h1,congrArg Subtype.val h2⟩
      · exact .inr ⟨congrArg Subtype.val h1,congrArg Subtype.val h2⟩
    refine ⟨unitEdge i + m,?_,?_⟩
    · rw [image_insert]
      exact Walk.step had hm
    · rw [Ordered.travel_add,Ordered.travel_add,he]
      cases e
      simp [i, Ordered.travel_unit]

/-- Restrict to the finite subtype of terminal vertices, apply the
ordinary all-city estimate there, and extend its walk using the
inclusion. Every numerical quantity is preserved. -/
theorem metric_from_all_city {ε : ℚ} (h : AllCity ε) : MetricRounding V ε := by
  intro d hm hp H q hcard hq r hr
  let dH := fun a b : ↥H => d a.val b.val
  have hmH : Split.Metric dH := ⟨fun a b => hm.nonneg _ _,
    fun a => hm.self _,fun a b => hm.symm _ _,fun a b c => hm.tri _ _ _⟩
  have hpH : ∀ a b : ↥H, a ≠ b → 0 < dH a b :=
    fun a b hn => hp a.val b.val (fun he => hn (Subtype.ext he))
  have hcH : 2 < Fintype.card ↥H := by simpa using hcard
  obtain ⟨n,hw,hb⟩ := h (↥H) dH hmH hpH hcH (restrictQ H q)
    (subtour_restrict hq) ⟨r,hr⟩
  obtain ⟨m,hm',he⟩ := lift_walk d hw
  rw [lift_univ] at hm'
  have heq : cost (pairCost d) (counts m) = cost (pairCost dH) (counts n) := he
  have hlen : Split.length dH (restrictQ H q) = Split.length d q :=
    length_restrict hq d
  exact ⟨m,hm',heq.trans_le (hb.trans_eq (congrArg (fun l => (3/2 - ε) * l) hlen))⟩

/-- The two formulations of the external TSP statement are equivalent. -/
theorem all_city_iff {ε : ℚ} :
    AllCity ε ↔ ∀ (A : Type) [Fintype A] [DecidableEq A], MetricRounding A ε := by
  constructor
  · intro h A _ _
    exact metric_from_all_city h
  · intro h A _ _ d hm hp hc q hq r
    exact h A d hm hp univ q (by simpa using hc) hq r (mem_univ _)

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The latest manuscript's strict-transfer inequality with the
ordinary all-city premise and arbitrary real feasible comparisons. -/
theorem strict_real {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (tsp : AllCity ε)
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧ ∀ x y, RealFeasible g r x y →
      (value c π W n : ℝ) ≤ (3/2 - (ε : ℝ)^3/16) * realLP c π y x :=
  TwoBudgets.strict_real_v6 he he' (metric_from_all_city tsp) g r c π conn hc hp

/-- As stated in the paper, the premise may concern actual Hamiltonian
tours. The ordinary all-city bound is an explicit theorem hypothesis. -/
theorem strict_tour {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (tsp : AllCityTour ε)
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧ ∀ x y, RealFeasible g r x y →
      (value c π W n : ℝ) ≤ (3/2 - (ε : ℝ)^3/16) * realLP c π y x :=
  strict_real he he' (all_city_tour_iff.mp tsp) g r c π conn hc hp

/-- The strict guarantee with the optimization model expanded, in the
same form as `PCTSP.Statement.three_halves`. -/
theorem strict_expanded {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (tsp : AllCityTour ε)
    (a b : E → V) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      ∃ e, (a e ∈ S ∧ b e ∉ S) ∨ (b e ∈ S ∧ a e ∉ S))
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ (W : Finset V) (n : E → ℕ), Walk ⟨a,b⟩ r r W n ∧
      ∀ (x : E → ℝ) (y : V → ℝ), (∀ e, 0 ≤ x e) → (∀ v, 0 ≤ y v) →
       (∀ v, y v ≤ 1) → y r = 1 →
       (∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ ∑ e ∈
        univ.filter (fun e => (a e ∈ S ∧ b e ∉ S) ∨ (b e ∈ S ∧ a e ∉ S)), x e) →
       (∑ e, (c e : ℝ) * n e) + (∑ v, if v ∈ W then (0 : ℝ) else π v) ≤
          (3/2 - (ε : ℝ)^3/16) *
          ((∑ e, (c e : ℝ) * x e) + (∑ v, (1-y v)*(π v : ℝ))) := by
  have hh : Connected (Graph.mk a b) := by
    intro S h h'
    obtain ⟨e,he⟩ := conn S h h'
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  obtain ⟨W,n,hw,hb⟩ := strict_tour he he' tsp _ r c π hh hc hp
  refine ⟨W,n,hw,?_⟩
  intro x y hx hy hy' hr hcuts
  simpa only [realLP,value,cost,counts,Rat.cast_add,Rat.cast_sum,
    Rat.cast_mul,Rat.cast_natCast,apply_ite Rat.cast,Rat.cast_zero] using
    hb x y ⟨hx,hy,hy',hr,hcuts⟩

/-- Numerical specialization; the named external metric-TSP theorem is
still an explicit hypothesis, not a new postulate. -/
theorem at_kko (tsp : AllCity Transfer.kko)
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧ ∀ x y, RealFeasible g r x y →
      (value c π W n : ℝ) ≤ (3/2 - (1/10^108)/16) * realLP c π y x :=
  by
    have hh : (Transfer.kko : ℝ)^3 = 1/10^108 := by
      simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
        congrArg (fun z : ℚ => (z : ℝ)) Transfer.kko_cube
    rw [← hh]
    exact strict_real Transfer.kko_pos Transfer.kko_range tsp g r c π conn hc hp

theorem mixed_finite {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (tsp : AllCity ε) : Edges.RealUniformMixed (3/2 - ε^3/24) :=
  TwoBudgets.mixed_real he he' ((all_city_iff).mp tsp)

theorem mixed_gap {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (tsp : AllCity ε) : Edges.RealUniformMixed (3/2 - ε^3/16) :=
  TwoBudgets.mixed_gap he he' ((all_city_iff).mp tsp)

end PCTSP.TransferV6
