module

public import PCTSP.CapacitySeparationV12
public import PCTSP.RealQuotaV6
public import Mathlib.Analysis.Convex.Extreme
public import PCTSP.ExecutableRestoreV8

@[expose] public section

/-! Monotone positive even quota extension of the capacity polyhedron in Appendix C. We use the equivalent proof by
nonnegative rational support tests: the previously certified discounted
join theorem applies to each such objective. -/
namespace PCTSP.QuotaCapacityV12
open Finset Model DiscountedV6
open CapacityV12 (objective coordinatewise_domination)
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- Exactly the coordinates in the manuscript: edges outside D, and
one additional coordinate per laminar region. -/
abbrev Coord (D : Finset E) (U : Finset (Finset V)) :=
  (↥((univ : Finset E) \ D)) ⊕ ↥U

abbrev Capacity (D : Finset E) (U : Finset (Finset V)) := Coord D U → ℝ

noncomputable def capVector (g : Graph V E) (D : Finset E) (U : Finset (Finset V))
    (Q : Finset V → ℕ) (z : E → ℝ) : Capacity D U :=
  Sum.elim (fun e => z e.1) (fun C => max ((∑ e ∈ g.cut C.1, z e) - Q C.1) 0)

noncomputable def forestVector (g : Graph V E) (D : Finset E) (U : Finset (Finset V))
    (Q : Finset V → ℕ) (J : Finset E) : Capacity D U :=
  capVector g D U Q (fun e => (ind J e : ℝ))

def Poly (g : Graph V E) (T : Finset V) (D : Finset E)
    (U : Finset (Finset V)) (Q : Finset V → ℕ) : Set (Capacity D U) :=
  {a | 0 ≤ a ∧ ∃ z, RealFeas g T z ∧ capVector g D U Q z ≤ a}

def Generators (g : Graph V E) (T : Finset V) (D : Finset E)
    (U : Finset (Finset V)) (Q : Finset V → ℕ) : Set (Capacity D U) :=
  {p | ∃ J, Join g T J ∧ Minimal g T J ∧ forestVector g D U Q J = p}

/-- Every proper nonempty subcut of every region crosses an internal
edge of D. The compatible forest D in the manuscript has this property. -/
def Compatible (g : Graph V E) (D : Finset E) (U : Finset (Finset V)) : Prop :=
  ∀ C ∈ U, ∀ S ⊂ C, S.Nonempty →
    ∃ e ∈ g.cut S, g.a e ∈ C ∧ g.b e ∈ C ∧ e ∈ D

variable {g : Graph V E} {T : Finset V} {D : Finset E} {U : Finset (Finset V)} {Q : Finset V → ℕ}

def len (p : Coord D U → ℚ) (e : E) : ℚ :=
  if h : e ∈ (univ : Finset E) \ D then p (.inl ⟨e,h⟩) else 0

def toll (p : Coord D U → ℚ) (C : Finset V) : ℚ :=
  if h : C ∈ U then p (.inr ⟨C,h⟩) else 0

private theorem len_nn (p : Coord D U → ℚ) (hp : ∀ i, 0 ≤ p i) (e : E) :
    0 ≤ len p e := by
  unfold len
  split
  · exact hp _
  · exact le_rfl

private theorem toll_nn (p : Coord D U → ℚ) (hp : ∀ i, 0 ≤ p i) (C : Finset V) :
    0 ≤ toll p C := by
  unfold toll
  split
  · exact hp _
  · exact le_rfl

private theorem free_len (hc : Compatible g D U) (p : Coord D U → ℚ) :
    Contraction.FreeInterior g U (len p) := by
  intro C hC S hS hs
  obtain ⟨e,he,ha,hb,hD⟩ := hc C hC S hS hs
  exact ⟨e,he,ha,hb,by simp [len,hD]⟩

private theorem objective_capVector (p : Coord D U → ℚ) (z : E → ℝ) :
    objective (fun i => (p i : ℝ)) (capVector g D U Q z) =
      RealQuotaV6.realEnergy g (len p) U (toll p) Q z := by
  unfold objective capVector RealQuotaV6.realEnergy
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  congr 1
  · calc
      _ = ∑ e : ↥((univ : Finset E) \ D), (len p e : ℝ) * z e := by
        apply sum_congr rfl
        intro e _
        simp [len,e.property]
      _ = ∑ e ∈ (univ : Finset E) \ D, (len p e : ℝ) * z e :=
        Finset.sum_coe_sort ((univ : Finset E) \ D) (fun e => (len p e : ℝ) * z e)
      _ = ∑ e, (len p e : ℝ) * z e := by
        apply sum_subset (subset_univ _)
        intro e _ he
        simp [len,he]
  · rw [← Finset.sum_coe_sort U
      (fun C => (toll p C : ℝ) * max ((∑ e ∈ g.cut C, z e) - Q C) 0)]
    apply sum_congr rfl
    intro C _
    simp [toll,C.property]

theorem generators_finite : (Generators g T D U Q).Finite := by
  apply (Set.finite_range (forestVector g D U Q)).subset
  rintro a ⟨J,_,_,rfl⟩
  exact ⟨J,rfl⟩

private theorem rational_objective_test
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hD : Compatible g D U)
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → Q A ≤ Q C)
    (hpos : ∀ C ∈ U, 0 < Q C) (hev : ∀ C ∈ U, Even (Q C))
    {a : Capacity D U} (ha : a ∈ Poly g T D U Q)
    (p : Coord D U → ℚ) (hp : ∀ i, 0 ≤ p i) :
    ∃ x ∈ Generators g T D U Q, objective (fun i => (p i : ℝ)) x ≤
      objective (fun i => (p i : ℝ)) a := by
  obtain ⟨ha0,z,hz,hza⟩ := ha
  obtain ⟨J,hJ,hmin,hle⟩ :=
    RealQuotaV6.real_rounding (x := z) lam ht (free_len hD p) (len_nn p hp) (fun C _ => toll_nn p hp C) mono hpos hev hz
  refine ⟨forestVector g D U Q J,⟨J,hJ,hmin,rfl⟩,?_⟩
  unfold forestVector
  rw [objective_capVector, ← RealQuotaV6.realEnergy_cast]
  refine (hle z hz).trans ?_
  rw [← objective_capVector]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hza i)
    ((Rat.cast_nonneg (K := ℝ)).mpr (hp i)))

/-- Strong form of Proposition capacities: a distribution over actual
T-join forests simultaneously meets every prescribed edge capacity and
expected positive-excess capacity. -/
theorem capacities_dominate
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hD : Compatible g D U)
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → Q A ≤ Q C)
    (hpos : ∀ C ∈ U, 0 < Q C) (hev : ∀ C ∈ U, Even (Q C))
    {a : Capacity D U} (ha : a ∈ Poly g T D U Q) :
    ∃ x ∈ convexHull ℝ (Generators g T D U Q), x ≤ a :=
  coordinatewise_domination generators_finite (rational_objective_test lam ht hD mono hpos hev ha)



/-- The exact epigraph inequalities used to define P in the manuscript. -/
theorem mem_poly_iff {a : Capacity D U} :
    a ∈ Poly g T D U Q ↔ 0 ≤ a ∧ ∃ z, RealFeas g T z ∧
    (∀ e : ↥((univ : Finset E) \ D), z e.1 ≤ a (.inl e)) ∧
    (∀ C : ↥U, (∑ e ∈ g.cut C.1, z e) ≤ (Q C.1 : ℝ) + a (.inr C)) := by
  constructor
  · rintro ⟨ha,z,hz,hbound⟩
    refine ⟨ha,z,hz,fun e => hbound (.inl e),fun C => ?_⟩
    have hh := hbound (.inr C)
    change max ((∑ e ∈ g.cut C.1, z e) - (Q C.1 : ℝ)) 0 ≤ a (.inr C) at hh
    linarith [le_max_left ((∑ e ∈ g.cut C.1, z e) - (Q C.1 : ℝ)) 0]
  · rintro ⟨ha,z,hz,he,hC⟩
    refine ⟨ha,z,hz,?_⟩
    intro i
    cases i with
    | inl e => exact he e
    | inr C =>
      change max ((∑ e ∈ g.cut C.1, z e) - (Q C.1 : ℝ)) 0 ≤ a (.inr C)
      exact max_le (by linarith [hC C]) (ha (.inr C))

theorem poly_upward {a b : Capacity D U} (ha : a ∈ Poly g T D U Q)
    (h : a ≤ b) : b ∈ Poly g T D U Q := by
  obtain ⟨ha0,z,hz,hza⟩ := ha
  exact ⟨ha0.trans h,z,hz,hza.trans h⟩

private theorem lin_mass (x y : E → ℝ) (r s : ℝ) (S : Finset E) :
    (∑ e ∈ S, (r • x + s • y) e) =
      r * (∑ e ∈ S, x e) + s * (∑ e ∈ S, y e) := by
  simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]

theorem poly_convex : Convex ℝ (Poly g T D U Q) := by
  rw [convex_iff_add_mem]
  intro a ha b hb r s hr hs hrs
  obtain ⟨ha0,x,hx,hxa,hxC⟩ := mem_poly_iff.mp ha
  obtain ⟨hb0,y,hy,hyb,hyC⟩ := mem_poly_iff.mp hb
  apply mem_poly_iff.mpr
  refine ⟨?_,r • x + s • y,⟨?_,?_⟩,?_,?_⟩
  · intro i
    change 0 ≤ r * a i + s * b i
    exact add_nonneg (mul_nonneg hr (ha0 i)) (mul_nonneg hs (hb0 i))
  · intro e
    change 0 ≤ r * x e + s * y e
    exact add_nonneg (mul_nonneg hr (hx.1 e)) (mul_nonneg hs (hy.1 e))
  · intro S hS
    rw [lin_mass]
    have h1 := mul_le_mul_of_nonneg_left (hx.2 S hS) hr
    have h2 := mul_le_mul_of_nonneg_left (hy.2 S hS) hs
    linarith
  · intro e
    change r * x e.1 + s * y e.1 ≤ r * a (.inl e) + s * b (.inl e)
    exact add_le_add (mul_le_mul_of_nonneg_left (hxa e) hr)
      (mul_le_mul_of_nonneg_left (hyb e) hs)
  · intro C
    rw [lin_mass]
    change _ ≤ (Q C.1 : ℝ) + (r * a (.inr C) + s * b (.inr C))
    have h1 := mul_le_mul_of_nonneg_left (hxC C) hr
    have h2 := mul_le_mul_of_nonneg_left (hyC C) hs
    have hQ : r*(Q C.1 : ℝ) + s*(Q C.1 : ℝ) = Q C.1 := by rw [← add_mul,hrs,one_mul]
    linarith

theorem generators_subset_poly : Generators g T D U Q ⊆ Poly g T D U Q := by
  rintro a ⟨J,hJ,hmin,rfl⟩
  have hf := realFeas_ind hJ
  refine ⟨?_, (fun e => (ind J e : ℝ)),hf,le_rfl⟩
  intro i
  cases i with
  | inl e => exact hf.1 e.1
  | inr C => exact le_max_right _ _

/-- Full equality of the capacity polyhedron and the upward convex hull
of the forest capacity vectors; in particular this certifies the
simultaneous domination assertion also for unrestricted real capacities. -/
theorem poly_eq_upward_hull
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hD : Compatible g D U)
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → Q A ≤ Q C)
    (hpos : ∀ C ∈ U, 0 < Q C) (hev : ∀ C ∈ U, Even (Q C)) :
    Poly g T D U Q = {a | ∃ b ∈ convexHull ℝ (Generators g T D U Q), b ≤ a} := by
  ext a
  constructor
  · exact capacities_dominate lam ht hD mono hpos hev
  · rintro ⟨b,hb,hba⟩
    exact poly_upward (convexHull_min generators_subset_poly poly_convex hb) hba

/-- Every extreme point of P is a forest vector as asserted in the
manuscript, not merely an integer vector. -/
theorem capacities_vertex
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hD : Compatible g D U)
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → Q A ≤ Q C)
    (hpos : ∀ C ∈ U, 0 < Q C) (hev : ∀ C ∈ U, Even (Q C))
    {a : Capacity D U} (ha : a ∈ (Poly g T D U Q).extremePoints ℝ) :
    ∃ J, Join g T J ∧ ExecutableRestoreV8.Acyclic g J ∧ forestVector g D U Q J = a := by
  obtain ⟨b,hb,hba⟩ := capacities_dominate lam ht hD mono hpos hev ha.1
  have hbp : b ∈ Poly g T D U Q := convexHull_min generators_subset_poly poly_convex hb
  have haeq : a = b := by
    have h := (poly_convex (g := g) (T := T) (D := D) (U := U) (Q := Q)).mem_extremePoints_iff_forall_add_sub.mp ha
    have hb' : a - (a - b) = b := by abel
    have hplus : a + (a - b) ∈ Poly g T D U Q :=
      poly_upward ha.1 (le_add_of_nonneg_right (sub_nonneg.mpr hba))
    have hminus : a - (a - b) ∈ Poly g T D U Q := by
      rw [hb']
      exact hbp
    exact sub_eq_zero.mp (h.2 _ hplus hminus)
  have hext : a ∈ (convexHull ℝ (Generators g T D U Q)).extremePoints ℝ := by
    refine ⟨haeq.symm ▸ hb,?_⟩
    intro x hx y hy hseg
    exact ha.2 (convexHull_min generators_subset_poly poly_convex hx)
      (convexHull_min generators_subset_poly poly_convex hy) hseg
  obtain ⟨J,hJ,hm,hvec⟩ := extremePoints_convexHull_subset hext
  exact ⟨J,hJ,fun H hs hpar => hm.acyclic hJ hs hpar,hvec⟩

/-- Explicit expression of the simultaneous expectation bounds for a
finite distribution over T-join forests. -/
theorem capacities_distribution
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hD : Compatible g D U)
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → Q A ≤ Q C)
    (hpos : ∀ C ∈ U, 0 < Q C) (hev : ∀ C ∈ U, Even (Q C))
    {a : Capacity D U} (ha : a ∈ Poly g T D U Q) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (J : ι → Finset E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, Join g T (J i) ∧ ExecutableRestoreV8.Acyclic g (J i)) ∧
      (∀ c, (∑ i, w i * forestVector g D U Q (J i) c) ≤ a c) := by
  obtain ⟨b,hb,hba⟩ := capacities_dominate lam ht hD mono hpos hev ha
  obtain ⟨ι,_,w,z,hw0,hw1,hz,hzw⟩ := mem_convexHull_iff_exists_fintype.mp hb
  have hz' : ∀ i, ∃ J, Join g T J ∧ Minimal g T J ∧ forestVector g D U Q J = z i := hz
  choose J hj hm he using hz'
  refine ⟨ι,inferInstance,w,J,hw0,hw1,fun i => ⟨hj i,fun H hs hpar => (hm i).acyclic (hj i) hs hpar⟩,?_⟩
  intro c
  have hzsum := congrFun hzw c
  have hh := hba c
  rw [← hzsum] at hh
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he] using hh

/-- Identification of the coordinates with the manuscript's
characteristic function and nonnegative integer positive excess. -/
theorem forestVector_edge (J : Finset E) (e : ↥((univ : Finset E) \ D)) :
    forestVector g D U Q J (.inl e) = if e.1 ∈ J then 1 else 0 := by
  by_cases h : e.1 ∈ J <;> simp [forestVector,capVector,ind,h]

theorem forestVector_region (J : Finset E) (C : ↥U) :
    forestVector g D U Q J (.inr C) =
      (((J ∩ g.cut C.1).card - Q C.1 : ℕ) : ℝ) := by
  have hh : (∑ e ∈ g.cut C.1, (ind J e : ℝ)) = ((J ∩ g.cut C.1).card : ℝ) := by
    exact_mod_cast (mass_ind J (g.cut C.1))
  change max ((∑ e ∈ g.cut C.1, (ind J e : ℝ)) - (Q C.1 : ℝ)) 0 = _
  rw [hh]
  by_cases h : Q C.1 ≤ (J ∩ g.cut C.1).card
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    have h' : ((J ∩ g.cut C.1).card : ℝ) ≤ Q C.1 := by
      exact_mod_cast (show (J ∩ g.cut C.1).card ≤ Q C.1 by omega)
    rw [max_eq_right (sub_nonpos.mpr h')]
    norm_num

/-- The nonempty capacity polyhedron has exactly the nonnegative
orthant as recession cone. Nonemptiness is needed if recession is
defined via feasibility from every starting point. -/
theorem recession_iff (hP : (Poly g T D U Q).Nonempty) (d : Capacity D U) :
    (∀ a ∈ Poly g T D U Q, ∀ t : ℝ, 0 ≤ t → a + t • d ∈ Poly g T D U Q) ↔ 0 ≤ d := by
  constructor
  · intro h i
    by_contra! hneg
    change d i < (0 : ℝ) at hneg
    obtain ⟨a,ha⟩ := hP
    have ha0 : 0 ≤ a i := ha.1 i
    let t := (a i + 1) / (-d i)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have hh := (h a ha t ht).1 i
    change 0 ≤ a i + t * d i at hh
    have hmul : t * (-d i) = a i + 1 := div_mul_cancel₀ _ (by linarith)
    linarith
  · intro hd a ha t ht
    exact poly_upward ha (le_add_of_nonneg_right (smul_nonneg ht hd))


#print axioms capacities_dominate
#print axioms capacities_vertex
#print axioms capacities_distribution
#print axioms recession_iff
end PCTSP.QuotaCapacityV12
