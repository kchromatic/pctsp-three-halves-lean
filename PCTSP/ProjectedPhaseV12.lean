module

public import PCTSP.ProjectedNearBoxV12

@[expose] public section

/-! Full single-phase mathematical guarantee for Appendix C's
projected-gradient algorithm. -/
namespace PCTSP.ProjectedBoxV12
open Finset Model ProjectedGradientV12
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
variable {l : E → ℚ} {p c : Finset V → ℚ} {Δ opt : ℚ}

def average (N : ℕ) (J : ℕ → Finset E) (e : E) : ℚ :=
  (∑ i ∈ range N, ind (J i) e) / N

lemma average_mass (N : ℕ) (J : ℕ → Finset E) (S : Finset E) :
    mass (average N J) S = (∑ i ∈ range N, mass (ind (J i)) S)/N := by
  unfold mass average
  rw [← sum_div,sum_comm]

lemma average_feas {N : ℕ} (hN : 0 < N) (J : ℕ → Finset E)
    (hj : ∀ i < N, Join g T (J i)) : EJ.Feas g T (average N J) := by
  have hn : (0 : ℚ) < N := by exact_mod_cast hN
  refine ⟨fun e => div_nonneg (sum_nonneg (fun i hi =>
    ((Interpolation.admissible_ind (hj i (mem_range.mp hi))).1 e).1)) hn.le,?_⟩
  intro S hs
  rw [average_mass,le_div_iff₀ hn,one_mul]
  calc
    (N : ℚ) = ∑ _i ∈ range N, (1 : ℚ) := by simp
    _ ≤ _ := sum_le_sum (fun i hi => (Interpolation.admissible_ind (hj i (mem_range.mp hi))).2 S hs)

lemma average_cost (N : ℕ) (J : ℕ → Finset E) (l : E → ℚ) :
    cost l (average N J) = (∑ i ∈ range N, cost l (ind (J i)))/N := by
  unfold cost average
  simp only [← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]

lemma average_affine {N : ℕ} (hN : 0 < N) (J : ℕ → Finset E)
    (q : Finset V → ℚ) :
    (N : ℚ) * affine g l U q (average N J) =
      ∑ i ∈ range N, affine g l U q (ind (J i)) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  unfold affine rates
  rw [average_cost,sum_add_distrib]
  simp only [average_mass,mul_add,← mul_sum]
  have hcost : (N : ℚ) * ((∑ i ∈ range N, cost l (ind (J i)))/N) =
      ∑ i ∈ range N, cost l (ind (J i)) := by field_simp
  rw [hcost]
  congr 1
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro C hC
  rw [← mul_sum, ← mul_assoc]
  have h : (∑ i ∈ range N, (mass (ind (J i)) (g.cut C)-2)) =
      (∑ i ∈ range N, mass (ind (J i)) (g.cut C)) - 2*N := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_comm]
  rw [h]
  field_simp
  <;> ring

lemma affine_diff (J : Finset E) (a b : Finset V → ℚ) :
    affine g l U a (ind J) - affine g l U b (ind J) =
      dot (fun C : ↥U => rates g (ind J) C.1) (fun C : ↥U => a C.1 - b C.1) := by
  unfold affine dot
  rw [Finset.sum_coe_sort U (fun C => rates g (ind J) C * (a C-b C))]
  simp only [mul_sub,sum_sub_distrib,mul_comm (rates g (ind J) _) (a _),
    mul_comm (rates g (ind J) _) (b _)]
  ring

def M (U : Finset (Finset V)) (E : Type) [Fintype E] : ℕ :=
  U.card * (Fintype.card E+2)^2

def N (U : Finset (Finset V)) (E : Type) [Fintype E] : ℕ := U.card^3 * M U E

lemma M_pos (hr : 0 < U.card) : 0 < M U E := by unfold M; positivity
lemma N_pos (hr : 0 < U.card) : 0 < N U E := by unfold N; have := M_pos (E := E) hr; positivity

lemma norm_bound (J : Finset E) :
    dot (fun C : ↥U => rates g (ind J) C.1) (fun C : ↥U => rates g (ind J) C.1) ≤ M U E := by
  unfold dot M
  calc
    _ ≤ ∑ _C : ↥U, ((Fintype.card E : ℚ)+2)^2 := by
      apply sum_le_sum
      intro C _
      have h : (0 : ℚ) ≤ (J ∩ g.cut C.1).card := by positivity
      have hh : ((J ∩ g.cut C.1).card : ℚ) ≤ Fintype.card E := by
        exact_mod_cast (card_le_univ (J ∩ g.cut C.1))
      have hc : (0 : ℚ) ≤ Fintype.card E := by positivity
      change (mass (ind J) (g.cut C.1)-2)*(mass (ind J) (g.cut C.1)-2) ≤ _
      rw [mass_ind]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show (0:ℚ) ≤
        (Fintype.card E : ℚ)+((J ∩ g.cut C.1).card : ℚ) by linarith)]
    _ = _ := by simp [Nat.cast_mul,Nat.cast_pow,Nat.cast_add]

/-- Every phase has a tested price attaining the desired half-gap.
The hypothesis hupdate is exactly the coordinatewise update of
Appendix C (the 0th price is the phase start). All forest choices
satisfying their affine minimum condition are allowed. -/
theorem phase_halves (hr : 0 < U.card) (hΔ : 0 < Δ)
    (hp : ∀ A ∈ U, 0 ≤ p A ∧ p A ≤ c A)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hl : ∀ e, 0 ≤ l e)
    (hf : Contraction.FreeInterior g U l)
    (hstart : ∀ J, Join g T J → opt-Δ ≤ affine g l U p (ind J))
    (hopt : ∀ J, Join g T J → opt ≤ score g l U c J)
    (q : ℕ → Finset V → ℚ) (J : ℕ → Finset E)
    (hq0 : ∀ C ∈ U, q 0 C = p C)
    (hj : ∀ i < N U E, Join g T (J i))
    (hupdate : ∀ i < N U E, ∀ C ∈ U,
      q (i+1) C = clip (c C) (q i C + Δ/(2*(M U E : ℚ))*rates g (ind (J i)) C)) :
    ∃ i < N U E, opt-Δ/2 ≤ affine g l U (q i) (ind (J i)) := by
  classical
  let n := N U E
  let m := (M U E : ℚ)
  let η := Δ/(2*m)
  have hn : 0 < n := N_pos hr
  have hm : 0 < m := by
    change (0 : ℚ) < (M U E : ℚ)
    exact_mod_cast (M_pos (E := E) hr)
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hη : 0 < η := by unfold η; positivity
  let z := average n J
  let b := pick U p c Δ (rates g z)
  have hz : EJ.Feas g T z := average_feas hn J hj
  have hb : ∀ C ∈ U, lower U p c Δ C ≤ b C ∧ b C ≤ upper U p c Δ C :=
    fun C hC => pick_interval hr hΔ hp (rates g z) C hC
  have hnear := nearbox_fractional hr hΔ hp lam ht hl hf (J 0)
    (hj 0 hn) hstart hopt z hz
  change opt ≤ affine g l U b z at hnear
  let q' : ℕ → ↥U → ℚ := fun i C => q i C.1
  let g' : ℕ → ↥U → ℚ := fun i C => rates g (ind (J i)) C.1
  let b' : ↥U → ℚ := fun C => b C.1
  let c' : ↥U → ℚ := fun C => c C.1
  have hb' : box c' b' := fun C =>
    ⟨(lower_nn hΔ hp C.1 C.property).trans (hb C.1 C.property).1,
      (hb C.1 C.property).2.trans (upper_le_cap C.1)⟩
  have hrad : ∀ C : ↥U, |q' 0 C-b' C| ≤ radius U Δ := by
    intro C
    change |q 0 C.1-b C.1| ≤ _
    rw [hq0 C.1 C.property]
    exact interval_near hr hΔ hp C.property (hb C.1 C.property).1 (hb C.1 C.property).2
  have hu : ∀ i < n, q' (i+1) = update c' η (q' i) (g' i) := by
    intro i hi
    funext C
    exact hupdate i hi C.1 C.property
  have hg : ∀ i < n, dot (g' i) (g' i) ≤ m := fun i _ => norm_bound (J i)
  let ψ := fun i => affine g l U (q i) (ind (J i))
  have hs : (∑ i ∈ range n, dot (g' i) (fun C => b' C-q' i C)) =
      (n : ℚ) * (affine g l U b z - (∑ i ∈ range n, ψ i)/n) := by
    have hh : ∀ i, dot (g' i) (fun C => b' C-q' i C) =
        affine g l U b (ind (J i)) - ψ i := fun i => (affine_diff (J i) b (q i)).symm
    rw [sum_congr rfl (fun i _ => hh i),sum_sub_distrib,← average_affine hn J b]
    change _ = _
    field_simp
    <;> ring
  have hbound := phase_bound hn hη (rnn hr hΔ) hb' hrad hu hg hs
  have hr' : (0 : ℚ) < U.card := by exact_mod_cast hr
  have hconstants := phase_constants (U.card : ℚ) m Δ hr' hm hΔ
  have hnr : (n : ℚ) = (U.card : ℚ)^3*m := by simp [n,N,m,Nat.cast_mul,Nat.cast_pow]
  rw [Fintype.card_coe,hnr] at hbound
  change _ ≤ (U.card : ℚ)*((U.card : ℚ)*Δ/2)^2/(2*(Δ/(2*m))*((U.card : ℚ)^3*m))+
    (Δ/(2*m))*m/2 at hbound
  rw [hconstants,← hnr] at hbound
  obtain ⟨i,hi,hmax⟩ := (range n).exists_max_image ψ (nonempty_range_iff.mpr (Nat.ne_of_gt hn))
  have hsum : (∑ k ∈ range n, ψ k) ≤ (n : ℚ)*ψ i := by
    calc
      _ ≤ ∑ _k ∈ range n, ψ i := sum_le_sum hmax
      _ = _ := by simp
  have hAvg : (∑ k ∈ range n, ψ k)/n ≤ ψ i := (div_le_iff₀ hn').mpr (by linarith)
  refine ⟨i,mem_range.mp hi,?_⟩
  change opt-Δ/2 ≤ ψ i
  linarith

end PCTSP.ProjectedBoxV12
