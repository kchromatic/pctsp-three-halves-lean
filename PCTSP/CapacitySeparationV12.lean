module

public import PCTSP.RealDiscountedV6
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-! A finite-dimensional separation principle for upward hulls. Testing
all nonnegative rational objectives suffices to certify simultaneous
coordinatewise domination by a convex combination. -/
namespace PCTSP.CapacityV12
open Finset Set
variable {ι : Type} [Fintype ι]

noncomputable def objective (p x : ι → ℝ) : ℝ := ∑ i, p i * x i

private theorem all_real_objectives {S : Set (ι → ℝ)} (hS : S.Finite)
    {a : ι → ℝ}
    (h : ∀ p : ι → ℚ, (∀ i, 0 ≤ p i) →
      ∃ x ∈ S, objective (fun i => (p i : ℝ)) x ≤
        objective (fun i => (p i : ℝ)) a)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ x ∈ S, objective p x ≤ objective p a := by
  let pos : (ι → ℝ) → (ι → ℝ) := fun c i => max (c i) 0
  let A : Set (ι → ℝ) := ⋃ x ∈ S, {c | objective (pos c) x ≤ objective (pos c) a}
  have hclosed : IsClosed A := by
    refine hS.isClosed_biUnion (fun x hx => ?_)
    apply isClosed_le <;> unfold objective
    all_goals
      apply continuous_finsetSum
      intro i _
      exact ((continuous_apply i).max continuous_const).mul continuous_const
  have hd : DenseRange (fun c : ι → ℚ => fun i => (c i : ℝ)) :=
    DenseRange.piMap (fun i => Rat.denseRange_cast)
  have he : (pos p) = p := funext (fun i => max_eq_left (hp i))
  have hm : p ∈ A := by
    refine hd.induction_on (p := fun c => c ∈ A) p hclosed (fun c => ?_)
    obtain ⟨x, hx, hle⟩ := h (fun i => max (c i) 0) (fun i => le_max_right _ _)
    have hpos : (fun i => ((max (c i) 0 : ℚ) : ℝ)) = pos (fun i => (c i : ℝ)) := by
      funext i
      simp [pos,Rat.cast_max]
    rw [hpos] at hle
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, hle⟩⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp hm
  obtain ⟨hxS,hxle⟩ := mem_iUnion.mp hx
  change objective (pos p) x ≤ objective (pos p) a at hxle
  exact ⟨x,hxS,he ▸ hxle⟩

/-- The nonnegative rational support tests precisely imply membership in
the upward hull of the convex hull of finitely many generators. -/
theorem coordinatewise_domination {S : Set (ι → ℝ)} (hS : S.Finite)
    {a : ι → ℝ}
    (h : ∀ p : ι → ℚ, (∀ i, 0 ≤ p i) →
      ∃ x ∈ S, objective (fun i => (p i : ℝ)) x ≤
        objective (fun i => (p i : ℝ)) a) :
    ∃ x ∈ convexHull ℝ S, x ≤ a := by
  classical
  by_contra hn
  let K := convexHull ℝ S
  have hdis : Disjoint (Iic a) K := by
    rw [Set.disjoint_left]
    exact fun x hx hxK => hn ⟨x,hxK,hx⟩
  obtain ⟨f,u,v,hleft,huv,hright⟩ :=
    geometric_hahn_banach_closed_compact (convex_Iic (𝕜 := ℝ) a)
      isClosed_Iic (convex_convexHull ℝ S) (hS.isCompact_convexHull ℝ) hdis
  let p : ι → ℝ := fun i => f (Pi.single i 1)
  have hp (i : ι) : 0 ≤ p i := by
    by_contra! hneg
    let t := (u - f a) / (-p i)
    have hfa : f a < u := hleft a (mem_Iic.mpr le_rfl)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ha' : a - t • Pi.single i 1 ∈ Iic a := by
      change a - t • Pi.single i (1 : ℝ) ≤ a
      exact sub_le_self _ (smul_nonneg ht (Pi.single_nonneg.mpr (by norm_num)))
    have hh := hleft _ ha'
    rw [map_sub, f.map_smul] at hh
    change f a - t * p i < u at hh
    have hmul : t * (-p i) = u - f a :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  have hf (x : ι → ℝ) : f x = objective p x := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    have hi : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [hi,f.map_smul]
    change x i * p i = p i * x i
    exact mul_comm _ _
  obtain ⟨x,hx,hxle⟩ := all_real_objectives hS h p hp
  have hfa := hleft a (mem_Iic.mpr le_rfl)
  have hfx := hright x (subset_convexHull ℝ S hx)
  rw [hf] at hfa hfx
  linarith

end PCTSP.CapacityV12
