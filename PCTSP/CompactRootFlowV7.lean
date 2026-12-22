module

public import PCTSP.RealLP

@[expose] public section

/-!
A compact formulation of the rooted prize-collecting cut LP.

Each commodity sends (2y_t) from the root to vertex (t), with two
directed copies of every (labelled) undirected edge.  Capacities apply
separately to each commodity; different commodities do not share capacity.
The root commodity may be identically zero.  The max-flow/min-cut
direction is exposed as an explicit theorem premise, suitable for
instantiation with a verified rational-flow implementation.
-/
namespace PCTSP.CompactRootFlowV7

open Finset
open Model

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]

/-- Difference between the forward and backward directed arc flows. -/
def net (f : E → Bool → ℚ) (e : E) : ℚ := f e false - f e true

/-- Incoming minus outgoing flow at a vertex. Loops cancel. -/
def balance (g : Graph V E) (f : E → Bool → ℚ) (v : V) : ℚ :=
  ∑ e, ((if g.b e = v then net f e else 0) -
        (if g.a e = v then net f e else 0))

/-- The sink receives demand d, the root sends it. The same source and
sink imposes zero net flow everywhere. -/
structure SingleFlow (g : Graph V E) (r t : V) (x : E → ℚ)
    (d : ℚ) (f : E → Bool → ℚ) : Prop where
  nonneg : ∀ e b, 0 ≤ f e b
  cap : ∀ e b, f e b ≤ x e
  cons : ∀ v, balance g f v = (if v = t then d else 0) - (if v = r then d else 0)

structure FeasibleFlow (g : Graph V E) (r : V) (x : E → ℚ)
    (y : V → ℚ) (f : V → E → Bool → ℚ) : Prop where
  hx : ∀ e, 0 ≤ x e
  hy0 : ∀ v, 0 ≤ y v
  hy1 : ∀ v, y v ≤ 1
  hyr : y r = 1
  flow : ∀ t, SingleFlow g r t x (2 * y t) (f t)

/-- The only imported mathematical interface for the reverse implication.
A binary solver is not assumed to be efficient by this predicate; it
states the usual rational max-flow/min-cut feasibility theorem. -/
def RationalFlowExists (g : Graph V E) (r : V) : Prop :=
  ∀ (t : V) (x : E → ℚ) (d : ℚ), t ≠ r →
    (∀ e, 0 ≤ x e) → 0 ≤ d →
    (∀ S : Finset V, r ∉ S → t ∈ S → d ≤ mass x (g.cut S)) →
    ∃ f, SingleFlow g r t x d f

omit [Fintype V] in
/-- Sum of balances across a shore equals net inflow across the boundary. -/
theorem sum_balance (g : Graph V E) (f : E → Bool → ℚ) (S : Finset V) :
    (∑ v ∈ S, balance g f v) =
      ∑ e, ((if g.b e ∈ S then net f e else 0) -
            (if g.a e ∈ S then net f e else 0)) := by
  classical
  unfold balance
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib]
  simp [eq_comm]

omit [Fintype V] in
/-- Every single feasible commodity is bounded above by each shore cut. -/
theorem cut_of_flow {g : Graph V E} {r t : V} {x : E → ℚ} {d : ℚ}
    {f : E → Bool → ℚ} (h : SingleFlow g r t x d f)
    (S : Finset V) (hs : r ∉ S) (ht : t ∈ S) :
    d ≤ mass x (g.cut S) := by
  classical
  have hd : (∑ v ∈ S, balance g f v) = d := by
    simp only [h.cons,sum_sub_distrib,sum_ite_eq',ht,hs,ite_true,ite_false,sub_zero]
  rw [sum_balance] at hd
  rw [← hd, mass, Graph.cut, sum_filter]
  apply sum_le_sum
  intro e _
  by_cases ha : g.a e ∈ S <;> by_cases hb : g.b e ∈ S <;>
    simp [ha,hb,net]
  · linarith [h.nonneg e false, h.cap e true]
  · linarith [h.nonneg e true, h.cap e false]

omit [Fintype V] in
/-- The compact flow formulation implies the original rooted cut LP. -/
theorem flow_to_cut {g : Graph V E} {r : V} {x : E → ℚ}
    {y : V → ℚ} {f : V → E → Bool → ℚ}
    (h : FeasibleFlow g r x y f) : Model.Feasible g r x y := by
  refine ⟨h.hx,h.hy0,h.hy1,h.hyr,?_⟩
  intro S hs t ht
  exact cut_of_flow (h.flow t) S hs ht

omit [Fintype V] in
/-- The converse uses the explicitly identified rational max-flow existence
interface, separately for every commodity. -/
theorem cut_to_flow {g : Graph V E} {r : V} {x : E → ℚ}
    {y : V → ℚ} (maxflow : RationalFlowExists g r)
    (h : Model.Feasible g r x y) : ∃ f, FeasibleFlow g r x y f := by
  classical
  have hs : ∀ t, ∃ f, SingleFlow g r t x (2 * y t) f := by
    intro t
    by_cases htr : t = r
    · subst t
      refine ⟨fun _ _ => 0,⟨fun _ _ => le_rfl,fun e _ => h.hx e,?_⟩⟩
      intro v
      simp [balance,net]
    · exact maxflow t x (2 * y t) htr h.hx (by linarith [h.hy0 t])
        (fun S hs ht => h.hcut S hs t ht)
  choose f hf using hs
  exact ⟨f,⟨h.hx,h.hy0,h.hy1,h.hyr,hf⟩⟩

omit [Fintype V] in
theorem flow_equiv {g : Graph V E} {r : V} {x : E → ℚ}
    {y : V → ℚ} (maxflow : RationalFlowExists g r) :
    (∃ f, FeasibleFlow g r x y f) ↔ Model.Feasible g r x y :=
  ⟨fun ⟨_,h⟩ => flow_to_cut h, cut_to_flow maxflow⟩

/-- Any rational optimizer of the compact LP is optimal in the rooted LP. -/
theorem optimal_transfer {g : Graph V E} {r : V} {c : E → ℚ}
    {π : V → ℚ} {x : E → ℚ} {y : V → ℚ} {f : V → E → Bool → ℚ}
    (maxflow : RationalFlowExists g r) (h : FeasibleFlow g r x y f)
    (hmin : ∀ x' y' f', FeasibleFlow g r x' y' f' →
      lp c π y x ≤ lp c π y' x') :
    Model.Feasible g r x y ∧
      ∀ x' y', Model.Feasible g r x' y' → lp c π y x ≤ lp c π y' x' := by
  refine ⟨flow_to_cut h,?_⟩
  intro x' y' hf
  obtain ⟨f',hf'⟩ := cut_to_flow maxflow hf
  exact hmin x' y' f' hf'

/-- The compact LP has a rational optimizer, conditional only on the
explicit rational flow feasibility premise. This is existence, not an
algorithmic running-time claim. -/
theorem optimum_exists (g : Graph V E) (r : V)
    (c : E → ℚ) (π : V → ℚ) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (maxflow : RationalFlowExists g r) :
    ∃ x y f, FeasibleFlow g r x y f ∧
      ∀ x' y' f', FeasibleFlow g r x' y' f' →
        lp c π y x ≤ lp c π y' x' := by
  obtain ⟨x,y,h,hmin⟩ := lp_min g r hc hp
  obtain ⟨f,hf⟩ := cut_to_flow maxflow h
  exact ⟨x,y,f,hf,fun x' y' f' hf' => hmin x' y' (flow_to_cut hf')⟩

/-- Transfer to the real cut-relaxation optimum using the existing
rational/real correspondence, with nonnegative rational costs. -/
theorem optimal_transfer_real {g : Graph V E} {r : V} {c : E → ℚ}
    {π : V → ℚ} {x : E → ℚ} {y : V → ℚ} {f : V → E → Bool → ℚ}
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (maxflow : RationalFlowExists g r) (h : FeasibleFlow g r x y f)
    (hmin : ∀ x' y' f', FeasibleFlow g r x' y' f' →
      lp c π y x ≤ lp c π y' x') :
    Model.Feasible g r x y ∧
      ∀ x' y', Model.RealFeasible g r x' y' →
        (lp c π y x : ℝ) ≤ realLP c π y' x' := by
  have hcut := optimal_transfer maxflow h hmin
  obtain ⟨u,v,hv,hm⟩ := lp_real_min g r hc hp
  refine ⟨hcut.1, ?_⟩
  intro x' y' hf
  exact (Rat.cast_le.mpr (hcut.2 u v hv)).trans (hm x' y' hf)


/-- Explicit column indices of the compact LP: original edge and vertex
variables, and two directed copies of each edge in each commodity. -/
abbrev Var (V E : Type) := E ⊕ (V ⊕ (V × (E × Bool)))

/-- Explicit row indices: lower bounds for x, lower/upper bounds for y,
two root equations, lower/upper bounds on arcs, and two balance equations. -/
abbrev Row (V E : Type) :=
  E ⊕ ((V × Bool) ⊕ (Bool ⊕ ((V × (E × (Bool × Bool))) ⊕ (V × (V × Bool)))))

def flatten (x : E → ℚ) (y : V → ℚ) (f : V → E → Bool → ℚ) : Var V E → ℚ
  | .inl e => x e
  | .inr (.inl v) => y v
  | .inr (.inr (t,e,b)) => f t e b

/-- A nonnegative slack for every row is equivalent to feasibility. -/
def rowSlack (g : Graph V E) (r : V) (x : E → ℚ) (y : V → ℚ)
    (f : V → E → Bool → ℚ) : Row V E → ℚ
  | .inl e => x e
  | .inr (.inl (v,false)) => y v
  | .inr (.inl (v,true)) => 1 - y v
  | .inr (.inr (.inl false)) => y r - 1
  | .inr (.inr (.inl true)) => 1 - y r
  | .inr (.inr (.inr (.inl (t,e,b,false)))) => f t e b
  | .inr (.inr (.inr (.inl (t,e,b,true)))) => x e - f t e b
  | .inr (.inr (.inr (.inr (t,v,false)))) =>
      balance g (f t) v - ((if v = t then 2 * y t else 0) - (if v = r then 2 * y t else 0))
  | .inr (.inr (.inr (.inr (t,v,true)))) =>
      ((if v = t then 2 * y t else 0) - (if v = r then 2 * y t else 0)) - balance g (f t) v

omit [Fintype V] in
theorem rows_iff {g : Graph V E} {r : V} {x : E → ℚ}
    {y : V → ℚ} {f : V → E → Bool → ℚ} :
    (∀ i, 0 ≤ rowSlack g r x y f i) ↔ FeasibleFlow g r x y f := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro e; exact h (.inl e)
    · intro v; exact h (.inr (.inl (v,false)))
    · intro v
      have hh := h (.inr (.inl (v,true)))
      simp only [rowSlack] at hh
      linarith
    · have h0 := h (.inr (.inr (.inl false)))
      have h1 := h (.inr (.inr (.inl true)))
      simp only [rowSlack] at h0 h1
      linarith
    · intro t
      refine ⟨?_,?_,?_⟩
      · intro e b; exact h (.inr (.inr (.inr (.inl (t,e,b,false)))))
      · intro e b
        have hh := h (.inr (.inr (.inr (.inl (t,e,b,true)))))
        simp only [rowSlack] at hh
        linarith
      · intro v
        have h0 := h (.inr (.inr (.inr (.inr (t,v,false)))))
        have h1 := h (.inr (.inr (.inr (.inr (t,v,true)))))
        simp only [rowSlack] at h0 h1
        linarith
  · intro h i
    rcases i with e | ⟨v,b⟩ | b | ⟨t,e,b,b'⟩ | ⟨t,v,b⟩
    · exact h.hx e
    · cases b with
      | false => exact h.hy0 v
      | true => simpa [rowSlack] using sub_nonneg.mpr (h.hy1 v)
    · cases b <;> simp [rowSlack,h.hyr]
    · cases b' with
      | false => exact (h.flow t).nonneg e b
      | true => simpa [rowSlack] using sub_nonneg.mpr ((h.flow t).cap e b)
    · cases b <;> simp [rowSlack,(h.flow t).cons]

omit [DecidableEq V] in
/-- Exactly m+n+2nm scalar variables, so O(nm+n+m). -/
theorem variable_count :
    Fintype.card (Var V E) = Fintype.card E + Fintype.card V +
      2 * Fintype.card V * Fintype.card E := by
  simp [Var]
  ring

omit [DecidableEq V] in
/-- Exactly m+2n+2+4nm+2n² inequalities (counting equalities twice). -/
theorem row_count :
    Fintype.card (Row V E) = Fintype.card E + 2 * Fintype.card V + 2 +
      4 * Fintype.card V * Fintype.card E + 2 * Fintype.card V ^ 2 := by
  simp [Row]
  ring


section ExplicitMatrix
variable [DecidableEq E]

/-- A signed Kronecker coordinate, with the coefficient in the first
argument and the row's chosen variable in the second. -/
def delta (a : ℚ) (j k : Var V E) : ℚ := if k = j then a else 0

def incidence (g : Graph V E) (v : V) (e : E) : ℚ :=
  (if g.b e = v then 1 else 0) - (if g.a e = v then 1 else 0)

def demand (r t v : V) : ℚ :=
  (if v = t then 2 else 0) - (if v = r then 2 else 0)

/-- Coefficients of an incoming-minus-outgoing balance row. -/
def balCoeff (g : Graph V E) (r t v : V) : Var V E → ℚ
  | .inl _ => 0
  | .inr (.inl u) => if u = t then - demand r t v else 0
  | .inr (.inr (u,e,b)) =>
      if u = t then if b then - incidence g v e else incidence g v e else 0

/-- Rational matrix with entries in {-2,-1,0,1,2}. -/
def coefficient (g : Graph V E) (r : V) : Row V E → Var V E → ℚ
  | .inl e => delta 1 (.inl e)
  | .inr (.inl (v,false)) => delta 1 (.inr (.inl v))
  | .inr (.inl (v,true)) => delta (-1) (.inr (.inl v))
  | .inr (.inr (.inl false)) => delta 1 (.inr (.inl r))
  | .inr (.inr (.inl true)) => delta (-1) (.inr (.inl r))
  | .inr (.inr (.inr (.inl (t,e,b,false)))) => delta 1 (.inr (.inr (t,e,b)))
  | .inr (.inr (.inr (.inl (t,e,b,true)))) => fun j =>
      delta 1 (.inl e) j + delta (-1) (.inr (.inr (t,e,b))) j
  | .inr (.inr (.inr (.inr (t,v,false)))) => balCoeff g r t v
  | .inr (.inr (.inr (.inr (t,v,true)))) => fun j => - balCoeff g r t v j

def constant : Row V E → ℚ
  | .inr (.inl (_,true)) => 1
  | .inr (.inr (.inl false)) => -1
  | .inr (.inr (.inl true)) => 1
  | _ => 0

private theorem delta_sum (z : Var V E → ℚ) (a : ℚ) (j : Var V E) :
    (∑ k, delta a j k * z k) = a * z j := by
  simp [delta,ite_mul]

omit [DecidableEq E] in
private theorem balance_sum (g : Graph V E) (r t v : V)
    (x : E → ℚ) (y : V → ℚ) (f : V → E → Bool → ℚ) :
    (∑ j, balCoeff g r t v j * flatten x y f j) =
      balance g (f t) v -
      ((if v = t then 2 * y t else 0) - (if v = r then 2 * y t else 0)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, balCoeff, flatten,
    zero_mul, sum_const_zero, zero_add, ite_mul, sum_ite_eq', mem_univ, ite_true,
    sum_ite_eq, Fintype.sum_bool, neg_mul]
  have h : (∑ e, (-(incidence g v e * f t e true) + incidence g v e * f t e false)) =
      balance g (f t) v := by
    unfold balance
    apply sum_congr rfl
    intro e _
    unfold incidence net
    split_ifs <;> ring
  -- In both Boolean branches the sums evaluate to the two directed arcs.
  -- Pull the commodity test outside the inner finite sums.
  simp only [Bool.false_eq_true, ite_false]
  have hsum : (∑ u : V, ∑ e : E,
      ((if u = t then -(incidence g v e * f u e true) else 0) +
       (if u = t then incidence g v e * f u e false else 0))) =
      ∑ e, (-(incidence g v e * f t e true) + incidence g v e * f t e false) := by
    calc
      _ = ∑ u : V, if u = t then ∑ e : E,
          (-(incidence g v e * f u e true) + incidence g v e * f u e false) else 0 := by
        apply sum_congr rfl
        intro u _
        by_cases hu : u = t <;> simp [hu]
      _ = _ := by simp
  rw [hsum,h]
  unfold demand
  split_ifs <;> ring

/-- The indexed constraints are genuinely a finite rational matrix
system, with the stated scalar row slacks. -/
theorem matrix_slack (g : Graph V E) (r : V) (x : E → ℚ) (y : V → ℚ)
    (f : V → E → Bool → ℚ) (i : Row V E) :
    rowSlack g r x y f i = constant i + (∑ j, coefficient g r i j * flatten x y f j) := by
  rcases i with e | ⟨v,b⟩ | b | ⟨t,e,b,b'⟩ | ⟨t,v,b⟩
  · simp only [rowSlack,constant,coefficient,delta_sum,flatten,zero_add,one_mul,neg_mul]
  · cases b <;> (simp only [rowSlack,constant,coefficient,delta_sum,flatten,zero_add,one_mul,neg_mul] <;> ring)
  · cases b <;> (simp only [rowSlack,constant,coefficient,delta_sum,flatten,zero_add,one_mul,neg_mul]; ring)
  · cases b' with
    | false => simp only [rowSlack,constant,coefficient,delta_sum,flatten,zero_add,one_mul,neg_mul]
    | true => simp only [rowSlack,constant,coefficient,add_mul,sum_add_distrib,delta_sum,flatten,zero_add,one_mul,neg_mul]; ring
  · cases b with
    | false => simp only [rowSlack,constant,coefficient,balance_sum,zero_add]
    | true => simp only [rowSlack,constant,coefficient,neg_mul,sum_neg_distrib,balance_sum,zero_add]; ring

/-- A standard explicit matrix description equivalent to the compact flow rows. -/
theorem matrix_iff {g : Graph V E} {r : V} {x : E → ℚ}
    {y : V → ℚ} {f : V → E → Bool → ℚ} :
    (∀ i, 0 ≤ constant i + (∑ j, coefficient g r i j * flatten x y f j)) ↔
      FeasibleFlow g r x y f := by
  simp only [← matrix_slack,rows_iff]

omit [Fintype V] [Fintype E] in
/-- Each compact constraint coefficient is an integer of magnitude at
most two. Separate coordinate classes ensure capacity rows never add
two equal signed-coordinate indicators. -/
theorem coefficient_small (g : Graph V E) (r : V) (i : Row V E)
    (j : Var V E) :
    (coefficient g r i j).num.natAbs ≤ 2 ∧ (coefficient g r i j).den = 1 := by
  rcases i with e | ⟨v,b⟩ | b | ⟨t,e,b,b'⟩ | ⟨t,v,b⟩
  · rcases j with e'|v|⟨t,e',b'⟩
    · simp [coefficient,delta]; split_ifs <;> norm_num
    · simp [coefficient,delta]
    · simp [coefficient,delta]
  · cases b <;> rcases j with e|v'|⟨t,e,b'⟩ <;>
      simp [coefficient,delta] <;> split_ifs <;> norm_num
  · cases b <;> rcases j with e|v|⟨t,e,b'⟩ <;>
      simp [coefficient,delta] <;> split_ifs <;> norm_num
  · cases b' <;> rcases j with e'|v|⟨t',e',d⟩ <;>
      simp [coefficient,delta] <;> split_ifs <;> norm_num
  · cases b <;> rcases j with e|v'|⟨t',e,d⟩ <;>
      simp [coefficient,balCoeff,demand,incidence] <;> split_ifs <;> norm_num

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem constant_small (i : Row V E) :
    (constant i).num.natAbs ≤ 1 ∧ (constant i).den = 1 := by
  rcases i with e | ⟨v,b⟩ | b | ⟨t,e,b,b'⟩ | ⟨t,v,b⟩
  · simp [constant]
  · cases b <;> simp [constant]
  · cases b <;> simp [constant]
  · cases b' <;> simp [constant]
  · cases b <;> simp [constant]

end ExplicitMatrix

end PCTSP.CompactRootFlowV7
