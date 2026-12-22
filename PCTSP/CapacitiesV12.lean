module

public import PCTSP.CapacitySeparationV12

@[expose] public section

/-! Section 6, the capacity polyhedron. We use the equivalent proof by
nonnegative rational support tests: the previously certified discounted
join theorem applies to each such objective. -/
namespace PCTSP.CapacityV12
open Finset Model DiscountedV6
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- Exactly the coordinates in the manuscript: edges outside D, and
one additional coordinate per laminar region. -/
abbrev Coord (D : Finset E) (U : Finset (Finset V)) :=
  (↥((univ : Finset E) \ D)) ⊕ ↥U

abbrev Capacity (D : Finset E) (U : Finset (Finset V)) := Coord D U → ℝ

noncomputable def capVector (g : Graph V E) (D : Finset E) (U : Finset (Finset V))
    (z : E → ℝ) : Capacity D U :=
  Sum.elim (fun e => z e.1) (fun C => max ((∑ e ∈ g.cut C.1, z e) - 2) 0)

noncomputable def forestVector (g : Graph V E) (D : Finset E) (U : Finset (Finset V))
    (J : Finset E) : Capacity D U :=
  capVector g D U (fun e => (ind J e : ℝ))

def Poly (g : Graph V E) (T : Finset V) (D : Finset E)
    (U : Finset (Finset V)) : Set (Capacity D U) :=
  {a | 0 ≤ a ∧ ∃ z, RealFeas g T z ∧ capVector g D U z ≤ a}

def Generators (g : Graph V E) (T : Finset V) (D : Finset E)
    (U : Finset (Finset V)) : Set (Capacity D U) :=
  {p | ∃ J, Join g T J ∧ Minimal g T J ∧ forestVector g D U J = p}

/-- Every proper nonempty subcut of every region crosses an internal
edge of D. The compatible forest D in the manuscript has this property. -/
def Compatible (g : Graph V E) (D : Finset E) (U : Finset (Finset V)) : Prop :=
  ∀ C ∈ U, ∀ S ⊂ C, S.Nonempty →
    ∃ e ∈ g.cut S, g.a e ∈ C ∧ g.b e ∈ C ∧ e ∈ D

variable {g : Graph V E} {T : Finset V} {D : Finset E} {U : Finset (Finset V)}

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
    objective (fun i => (p i : ℝ)) (capVector g D U z) =
      realEnergy g (len p) U (toll p) z := by
  unfold objective capVector realEnergy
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
      (fun C => (toll p C : ℝ) * max ((∑ e ∈ g.cut C, z e) - 2) 0)]
    apply sum_congr rfl
    intro C _
    simp [toll,C.property]

theorem generators_finite : (Generators g T D U).Finite := by
  apply (Set.finite_range (forestVector g D U)).subset
  rintro a ⟨J,_,_,rfl⟩
  exact ⟨J,rfl⟩

private theorem rational_objective_test
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hD : Compatible g D U)
    {a : Capacity D U} (ha : a ∈ Poly g T D U)
    (p : Coord D U → ℚ) (hp : ∀ i, 0 ≤ p i) :
    ∃ x ∈ Generators g T D U, objective (fun i => (p i : ℝ)) x ≤
      objective (fun i => (p i : ℝ)) a := by
  obtain ⟨ha0,z,hz,hza⟩ := ha
  obtain ⟨J,hJ,hmin,hle⟩ :=
    real_rounding (x := z) lam ht (free_len hD p) (len_nn p hp) (fun C _ => toll_nn p hp C) hz
  refine ⟨forestVector g D U J,⟨J,hJ.1,hmin,rfl⟩,?_⟩
  unfold forestVector
  rw [objective_capVector, ← realEnergy_cast]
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
    {a : Capacity D U} (ha : a ∈ Poly g T D U) :
    ∃ x ∈ convexHull ℝ (Generators g T D U), x ≤ a :=
  coordinatewise_domination generators_finite (rational_objective_test lam ht hD ha)

end PCTSP.CapacityV12
