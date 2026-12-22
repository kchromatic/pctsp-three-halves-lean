module

public import PCTSP.CapacitiesV12
public import Mathlib.Analysis.Convex.Extreme
public import PCTSP.ExecutableRestoreV8

@[expose] public section

namespace PCTSP.CapacityV12
open Finset Model DiscountedV6
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable {g : Graph V E} {T : Finset V} {D : Finset E} {U : Finset (Finset V)}

/-- The exact epigraph inequalities used to define P in the manuscript. -/
theorem mem_poly_iff {a : Capacity D U} :
    a ∈ Poly g T D U ↔ 0 ≤ a ∧ ∃ z, RealFeas g T z ∧
    (∀ e : ↥((univ : Finset E) \ D), z e.1 ≤ a (.inl e)) ∧
    (∀ C : ↥U, (∑ e ∈ g.cut C.1, z e) ≤ 2 + a (.inr C)) := by
  constructor
  · rintro ⟨ha,z,hz,hbound⟩
    refine ⟨ha,z,hz,fun e => hbound (.inl e),fun C => ?_⟩
    have hh := hbound (.inr C)
    change max ((∑ e ∈ g.cut C.1, z e) - 2) 0 ≤ a (.inr C) at hh
    linarith [le_max_left ((∑ e ∈ g.cut C.1, z e) - 2) 0]
  · rintro ⟨ha,z,hz,he,hC⟩
    refine ⟨ha,z,hz,?_⟩
    intro i
    cases i with
    | inl e => exact he e
    | inr C =>
      change max ((∑ e ∈ g.cut C.1, z e) - 2) 0 ≤ a (.inr C)
      exact max_le (by linarith [hC C]) (ha (.inr C))

theorem poly_upward {a b : Capacity D U} (ha : a ∈ Poly g T D U)
    (h : a ≤ b) : b ∈ Poly g T D U := by
  obtain ⟨ha0,z,hz,hza⟩ := ha
  exact ⟨ha0.trans h,z,hz,hza.trans h⟩

private theorem lin_mass (x y : E → ℝ) (r s : ℝ) (S : Finset E) :
    (∑ e ∈ S, (r • x + s • y) e) =
      r * (∑ e ∈ S, x e) + s * (∑ e ∈ S, y e) := by
  simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]

theorem poly_convex : Convex ℝ (Poly g T D U) := by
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
    change _ ≤ 2 + (r * a (.inr C) + s * b (.inr C))
    have h1 := mul_le_mul_of_nonneg_left (hxC C) hr
    have h2 := mul_le_mul_of_nonneg_left (hyC C) hs
    linarith

theorem generators_subset_poly : Generators g T D U ⊆ Poly g T D U := by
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
    (ht : ∀ C ∈ U, Disjoint T C) (hD : Compatible g D U) :
    Poly g T D U = {a | ∃ b ∈ convexHull ℝ (Generators g T D U), b ≤ a} := by
  ext a
  constructor
  · exact capacities_dominate lam ht hD
  · rintro ⟨b,hb,hba⟩
    exact poly_upward (convexHull_min generators_subset_poly poly_convex hb) hba

/-- Every extreme point of P is a forest vector as asserted in the
manuscript, not merely an integer vector. -/
theorem capacities_vertex
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hD : Compatible g D U)
    {a : Capacity D U} (ha : a ∈ (Poly g T D U).extremePoints ℝ) :
    ∃ J, Join g T J ∧ ExecutableRestoreV8.Acyclic g J ∧ forestVector g D U J = a := by
  obtain ⟨b,hb,hba⟩ := capacities_dominate lam ht hD ha.1
  have hbp : b ∈ Poly g T D U := convexHull_min generators_subset_poly poly_convex hb
  have haeq : a = b := by
    have h := (poly_convex (g := g) (T := T) (D := D) (U := U)).mem_extremePoints_iff_forall_add_sub.mp ha
    have hb' : a - (a - b) = b := by abel
    have hplus : a + (a - b) ∈ Poly g T D U :=
      poly_upward ha.1 (le_add_of_nonneg_right (sub_nonneg.mpr hba))
    have hminus : a - (a - b) ∈ Poly g T D U := by
      rw [hb']
      exact hbp
    exact sub_eq_zero.mp (h.2 _ hplus hminus)
  have hext : a ∈ (convexHull ℝ (Generators g T D U)).extremePoints ℝ := by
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
    {a : Capacity D U} (ha : a ∈ Poly g T D U) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (J : ι → Finset E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, Join g T (J i) ∧ ExecutableRestoreV8.Acyclic g (J i)) ∧
      (∀ c, (∑ i, w i * forestVector g D U (J i) c) ≤ a c) := by
  obtain ⟨b,hb,hba⟩ := capacities_dominate lam ht hD ha
  obtain ⟨ι,_,w,z,hw0,hw1,hz,hzw⟩ := mem_convexHull_iff_exists_fintype.mp hb
  have hz' : ∀ i, ∃ J, Join g T J ∧ Minimal g T J ∧ forestVector g D U J = z i := hz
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
    forestVector g D U J (.inl e) = if e.1 ∈ J then 1 else 0 := by
  by_cases h : e.1 ∈ J <;> simp [forestVector,capVector,ind,h]

theorem forestVector_region (J : Finset E) (C : ↥U) :
    forestVector g D U J (.inr C) =
      (((J ∩ g.cut C.1).card - 2 : ℕ) : ℝ) := by
  have hh : (∑ e ∈ g.cut C.1, (ind J e : ℝ)) = ((J ∩ g.cut C.1).card : ℝ) := by
    exact_mod_cast (mass_ind J (g.cut C.1))
  change max ((∑ e ∈ g.cut C.1, (ind J e : ℝ)) - 2) 0 = _
  rw [hh]
  by_cases h : 2 ≤ (J ∩ g.cut C.1).card
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
    norm_num
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    have h' : ((J ∩ g.cut C.1).card : ℝ) ≤ 2 := by
      exact_mod_cast (show (J ∩ g.cut C.1).card ≤ 2 by omega)
    rw [max_eq_right (sub_nonpos.mpr h')]
    norm_num

/-- The nonempty capacity polyhedron has exactly the nonnegative
orthant as recession cone. Nonemptiness is needed if recession is
defined via feasibility from every starting point. -/
theorem recession_iff (hP : (Poly g T D U).Nonempty) (d : Capacity D U) :
    (∀ a ∈ Poly g T D U, ∀ t : ℝ, 0 ≤ t → a + t • d ∈ Poly g T D U) ↔ 0 ≤ d := by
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

/-- The compatibility predicate is exactly the free-interior property
of the already certified constructor's 0/1 length function. -/
theorem compatible_iff_free_indicator :
    Compatible g D U ↔ Contraction.FreeInterior g U (ExecutableRestoreV8.indicator D) := by
  constructor
  · intro h C hC S hS hs
    obtain ⟨e,he,ha,hb,hD⟩ := h C hC S hS hs
    exact ⟨e,he,ha,hb,by simp [ExecutableRestoreV8.indicator,hD]⟩
  · intro h C hC S hS hs
    obtain ⟨e,he,ha,hb,h0⟩ := h C hC S hS hs
    exact ⟨e,he,ha,hb,by simpa [ExecutableRestoreV8.indicator] using h0⟩

end PCTSP.CapacityV12

#print axioms PCTSP.CapacityV12.capacities_vertex
#print axioms PCTSP.CapacityV12.capacities_distribution
#print axioms PCTSP.CapacityV12.poly_eq_upward_hull
#print axioms PCTSP.CapacityV12.recession_iff
#print axioms PCTSP.CapacityV12.compatible_iff_free_indicator
