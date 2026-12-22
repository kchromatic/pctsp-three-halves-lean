module

public import PCTSP.QuotaDirection
public import PCTSP.MultiPortProject
public import PCTSP.RealDiscountedV6

@[expose] public section

/-! Arbitrary positive even caps with monotone allowances. -/
namespace PCTSP.Quota
open Finset Model Interpolation TwinStep
open Contraction (FreeInterior)
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {T : Finset V} {U : Finset (Finset V)} {g : Graph V E}
    {l z : E → ℚ} {w : Finset V → ℚ} {q : Finset V → ℕ}

omit [Fintype V] [DecidableEq E] in
theorem energy_mono {a b : E → ℚ} (hl : ∀ e, 0 ≤ l e)
    (hw : ∀ C ∈ U, 0 ≤ w C) (h : ∀ e, a e ≤ b e) :
    energy g l U w (fun C => q C) a ≤ energy g l U w (fun C => q C) b := by
  apply add_le_add
  · exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (hl e)
  · apply sum_le_sum
    intro C hc
    exact mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub (sum_le_sum (fun e _ => h e)) le_rfl) le_rfl) (hw C hc)

/-- The general quota appendix, for rational points. The returned forest
can be obtained by pruning the final edge set of a bounded interpolation trace. -/
theorem rounding_even
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (mono : ∀ A ∈ U, ∀ C ∈ U, C ⊆ A → q A ≤ q C)
    (hp : ∀ C ∈ U, 0 < q C) (hev : ∀ C ∈ U, Even (q C))
    (hz : EJ.Feas g T z) :
    ∃ n J K, Execution g T l U w (fun C => q C) (clip z) n J ∧
      K ⊆ J ∧ Join g T K ∧ Minimal g T K ∧
      energy g l U w (fun C => q C) (ind K) ≤ energy g l U w (fun C => q C) z ∧
      n ≤ U.card + 1 := by
  have capSolver (G : Graph (Finset V) E) (Y R : Finset (Finset V)) (x c : E → ℚ)
      (hR : R ⊆ U) (hx : EJ.Feas G Y x)
      (hb : ∀ v ∈ R, mass x (G.cut {v}) ≤ q v) (hd : Disjoint Y R) (hc : ∀ e, 0 ≤ c e) :
      ∃ J, Join G Y J ∧ cost c (ind J) ≤ cost c x ∧
        ∀ v ∈ R, (J ∩ G.cut {v}).card ≤ q v := by
    let p : Finset V → ℕ := fun v => if v ∈ R then q v else 1
    have hpp : ∀ v, 0 < p v := by
      intro v; by_cases hv : v ∈ R
      · simpa [p,hv] using hp v (hR hv)
      · simp [p,hv]
    have hpe : ∀ v ∈ R, Even (p v) := fun v hv => by simpa [p,hv] using hev v (hR hv)
    have hpb : ∀ v ∈ R, mass x (G.cut {v}) ≤ p v := fun v hv => by
      simpa [p,hv] using hb v hv
    obtain ⟨J,hj,hc',hdeg⟩ := MultiPortV6.capped hpp hpe hx hpb hd hc
    exact ⟨J,hj,hc',fun v hv => by simpa [p,hv] using hdeg v hv⟩
  obtain ⟨n,J,ex,hj,hv,hn⟩ := rounding_general lam ht hf hl hw mono capSolver hz
  obtain ⟨K,hK,hs,hm⟩ := cycle_prune hj
  have hi : ∀ e, ind K e ≤ ind J e := by
    intro e
    by_cases he : e ∈ K
    · simp [ind,he,hK he]
    · simp [ind,he]; split <;> norm_num
  exact ⟨n,J,K,ex,hK,hs,hm,(energy_mono hl hw hi).trans hv,hn⟩

end PCTSP.Quota
