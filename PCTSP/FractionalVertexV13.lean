module

public import PCTSP.FreeInteriorExampleV6
public import PCTSP.CapacityPolyhedronV12

@[expose] public section

/-! Appendix A.2, Figure "Fractional optimum". Edge 4 is the free edge.
The one slack variable belongs to C, with no unused coordinates. -/
namespace PCTSP.FreeInteriorExampleV6
open Finset Model DiscountedV6 CapacityV12
set_option maxHeartbeats 1500000
noncomputable section

abbrev X := (E → ℝ) × ℝ
def epigraph : Set X := {x | RealFeas g T x.1 ∧ (∀ e, x.1 e ≤ 1) ∧
  0 ≤ x.2 ∧ x.2 ≤ Fintype.card E ∧ (∑ e ∈ g.cut C, x.1 e) ≤ 2+x.2}
def half : X := ((fun e => if e = 4 then 0 else 1/2),0)
def free : Finset E := {4}

theorem cutC : g.cut C = {0,1,2,3} := by decide
theorem spoke_sum (x : E → ℝ) : ∑ e ∈ g.cut C, x e = x 0 + (x 1 + (x 2 + x 3)) := by
  rw [cutC]
  norm_num [Finset.sum_insert]
theorem half_mass : ∑ e ∈ g.cut C, half.1 e = 2 := by
  rw [spoke_sum]
  norm_num [half]

theorem half_mix (e : E) : half.1 e = ((ind J0 e : ℝ) + (ind J2 e : ℝ))/2 := by
  fin_cases e <;> norm_num [half,ind,J0,J2]

theorem half_feasible : half ∈ epigraph := by
  refine ⟨⟨fun e => ?_,?_⟩,fun e => ?_,le_rfl,by simp [half],by rw [half_mass]; simp [half]⟩
  · simp only [half]; split <;> norm_num
  · intro S h
    have h₀ := (realFeas_ind all_joins.1).2 S h
    have h₂ := (realFeas_ind all_joins.2.2.2).2 S h
    simp only [half_mix,← sum_div,sum_add_distrib]
    linarith
  · simp only [half]; split <;> norm_num

private theorem singleton_rows {x : X} (h : x ∈ epigraph) :
    1 ≤ x.1 0 + x.1 5 ∧ 1 ≤ x.1 1 + x.1 6 ∧
    1 ≤ x.1 2 + x.1 5 ∧ 1 ≤ x.1 3 + x.1 6 ∧
    1 ≤ x.1 1 + (x.1 4 + x.1 5) := by
  have ha := h.1.2 {0} (by rw [oddCut,Nat.odd_iff]; decide)
  have hb := h.1.2 {1} (by rw [oddCut,Nat.odd_iff]; decide)
  have hc := h.1.2 {2} (by rw [oddCut,Nat.odd_iff]; decide)
  have hd := h.1.2 {3} (by rw [oddCut,Nat.odd_iff]; decide)
  have he := h.1.2 {0,4} (by rw [oddCut,Nat.odd_iff]; decide)
  rw [show g.cut {0} = {0,5} by decide] at ha
  rw [show g.cut {1} = {1,6} by decide] at hb
  rw [show g.cut {2} = {2,5} by decide] at hc
  rw [show g.cut {3} = {3,6} by decide] at hd
  rw [show g.cut {0,4} = {1,4,5} by decide] at he
  norm_num [Finset.sum_insert] at ha hb hc hd he
  exact ⟨ha,hb,hc,hd,he⟩

/-- At τ = 0 the only nonzero length coefficients are those of 5 and 6.
The coefficient of the single slack variable is one. -/
theorem half_optimal : half.1 5 + half.1 6 + half.2 = 1 ∧
    ∀ x ∈ epigraph, 1 ≤ x.1 5 + x.1 6 + x.2 := by
  refine ⟨by norm_num [half],?_⟩
  intro x hx
  obtain ⟨ha,hb,hc,hd,_⟩ := singleton_rows hx
  have h := hx.2.2.2.2
  rw [spoke_sum] at h
  linarith [hx.2.2.1]

private theorem tight_row {r s a b c : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r+s = 1)
    (ha : c ≤ a) (hb : c ≤ b) (he : r*a + s*b = c) : a = c := by
  by_contra hn
  have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne ha (Ne.symm hn)) hr
  linarith only [hlt,mul_le_mul_of_nonneg_left hb hs.le,congrArg (fun t => t*c) h,he]

/-- All tight rows pass to either endpoint of an open segment. -/
theorem half_vertex : half ∈ epigraph.extremePoints ℝ := by
  refine ⟨half_feasible,?_⟩
  intro x hx y hy
  rintro ⟨r,s,hr,hs,hrs,he⟩
  have z (e : E) : r * x.1 e + s * y.1 e = half.1 e :=
    congrArg (fun u : X => u.1 e) he
  have zσ : r * x.2 + s * y.2 = 0 := congrArg Prod.snd he
  have hσ := tight_row hr hs hrs hx.2.2.1 hy.2.2.1 zσ
  have h₄ := tight_row hr hs hrs (hx.1.1 4) (hy.1.1 4) (by simpa [half] using z 4)
  have h₀ := z 0
  have h₁ := z 1
  have h₂ := z 2
  have h₃ := z 3
  have h₅ := z 5
  have h₆ := z 6
  norm_num [half] at h₀ h₁ h₂ h₃ h₅ h₆
  obtain ⟨a,b,c,d,e⟩ := singleton_rows hx
  obtain ⟨a',b',c',d',e'⟩ := singleton_rows hy
  have A := tight_row hr hs hrs a a' (by linarith only [h₀,h₅])
  have B := tight_row hr hs hrs b b' (by linarith only [h₁,h₆])
  have F := tight_row hr hs hrs c c' (by linarith only [h₂,h₅])
  have G := tight_row hr hs hrs d d' (by linarith only [h₃,h₆])
  have H := tight_row hr hs hrs e e' (by
    have h := z 4
    norm_num [half] at h
    linarith only [h₁,h,h₅])
  have row (u : X) (hu : u ∈ epigraph) :
      (-2:ℝ) ≤ u.2 - (u.1 0 + (u.1 1 + (u.1 2 + u.1 3))) := by
    have h := hu.2.2.2.2
    rw [spoke_sum] at h
    linarith
  have L := tight_row hr hs hrs (row x hx) (row y hy) (by linarith only [zσ,h₀,h₁,h₂,h₃])
  apply Prod.ext _ hσ
  funext i
  fin_cases i <;> norm_num [half] <;> linarith only [A,B,F,G,H,L,h₄,hσ]

theorem two_forests :
    (Join g T J1 ∧ Model.Minimal g T J1) ∧ (Join g T J1' ∧ Model.Minimal g T J1') := by
  refine ⟨⟨all_joins.2.1,?_⟩,⟨all_joins.2.2.1,?_⟩⟩
  · intro H hs hh
    rcases classify H (fun v => hh {v}) with rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : ¬J0 ⊆ J1) hs)
    · rfl
    · exact False.elim ((by decide : ¬J1' ⊆ J1) hs)
    · exact False.elim ((by decide : ¬J2 ⊆ J1) hs)
  · intro H hs hh
    rcases classify H (fun v => hh {v}) with rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : ¬J0 ⊆ J1') hs)
    · exact False.elim ((by decide : ¬J1 ⊆ J1') hs)
    · rfl
    · exact False.elim ((by decide : ¬J2 ⊆ J1') hs)

theorem half_projection :
    (1/2:ℝ) • forestVector g free U J1 + (1/2:ℝ) • forestVector g free U J1' =
      capVector g free U half.1 := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases i with
  | inl e =>
    rw [forestVector_edge,forestVector_edge]
    obtain ⟨e,he⟩ := e
    change _ = half.1 e
    fin_cases e <;> norm_num [free] at he <;> norm_num [half,J1,J1']
  | inr S =>
    rw [forestVector_region,forestVector_region]
    obtain ⟨S,hS⟩ := S
    have hs : S = C := mem_singleton.mp hS
    subst S
    change (1/2:ℝ) * (((J1 ∩ g.cut C).card - 2 : ℕ) : ℝ) +
      (1/2:ℝ) * (((J1' ∩ g.cut C).card - 2 : ℕ) : ℝ) =
        max ((∑ e ∈ g.cut C, half.1 e) - 2) 0
    rw [half_mass,show (J1 ∩ g.cut C).card = 2 by decide,
      show (J1' ∩ g.cut C).card = 2 by decide]
    norm_num

theorem projected_not_vertex :
    capVector g free U half.1 ∈ Poly g T free U ∧
    capVector g free U half.1 ∉ (Poly g T free U).extremePoints ℝ := by
  have hx : forestVector g free U J1 ∈ Poly g T free U :=
    generators_subset_poly ⟨J1,two_forests.1.1,two_forests.1.2,rfl⟩
  have hy : forestVector g free U J1' ∈ Poly g T free U :=
    generators_subset_poly ⟨J1',two_forests.2.1,two_forests.2.2,rfl⟩
  constructor
  · rw [← half_projection]
    exact poly_convex hx hy (by norm_num) (by norm_num) (by norm_num)
  · intro hv
    have h := hv.2 hx hy ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,half_projection⟩
    let i : ↥((univ : Finset E) \ free) := ⟨5,by decide⟩
    have he := congrFun h (.inl i)
    rw [forestVector_edge] at he
    change (if (5:E) ∈ J1 then (1:ℝ) else 0) = half.1 5 at he
    norm_num [half,J1] at he

end
end PCTSP.FreeInteriorExampleV6
