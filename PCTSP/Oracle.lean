module

public import PCTSP.Recover
public import PCTSP.Switch
public import PCTSP.Lift

@[expose] public section

/-!
# Exact restricted price LP and its use as a deletion oracle

Deleting an edge need not change the ambient edge type: make the edge a
loop, and discard this label after solving. All crossing counts are then
exactly those in the restricted graph. This makes the same unrestricted
pricing theorem apply independently to every support query.
-/
namespace PCTSP.Recovery
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
  {g : Graph V E} {T : Finset V} {D H J : Finset E} {l : E → ℚ}
  {U : Finset (Finset V)} {d p : Finset V → ℚ} {oracle : Finset E → ℚ} {ξ : ℚ}

def affine (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (p : Finset V → ℚ) (j : JoinSpace g T) : ℚ :=
  length g T l j + Pricing.lin (passages g T) p U j

/-- Feasibility in the box plus one inequality per supported join. -/
def PriceFeasible (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (d : Finset V → ℚ) (H : Finset E) (ξ : ℚ) (p : Finset V → ℚ) : Prop :=
  Pricing.box U (fun A => 2 * d A) p ∧
  ∀ j : JoinSpace g T, j.val ⊆ H → ξ ≤ affine g T l U p j

def PriceValue (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (d : Finset V → ℚ) (H : Finset E) (ξ : ℚ) : Prop :=
  (∃ p, PriceFeasible g T l U d H ξ p) ∧
  ∀ η q, PriceFeasible g T l U d H η q → η ≤ ξ

def PriceOracle (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (d : Finset V → ℚ) (D : Finset E) (oracle : Finset E → ℚ) : Prop :=
  ∀ H, D ⊆ H → PriceValue g T l U d H (oracle H)

/-- Modified length for the ordinary minimum-join separation problem. -/
def reprice (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V)) (p : Finset V → ℚ) :=
  fun e => l e + Second.load g U (fun A => p A / 2) e

theorem reprice_nonneg (hl : ∀ e, 0 ≤ l e)
    (hp : Pricing.box U (fun A => 2 * d A) p) (e : E) : 0 ≤ reprice g l U p e := by
  apply add_nonneg (hl e)
  apply sum_nonneg
  intro A ha
  split
  · exact div_nonneg (hp A ha).1 (by norm_num)
  · exact le_rfl

theorem affine_eq (ht : ∀ A ∈ U, Disjoint T A) (j : JoinSpace g T) :
    affine g T l U p j = length g T (reprice g l U p) j - ∑ A ∈ U, p A := by
  have he : length g T (reprice g l U p) j = length g T l j +
      ∑ A ∈ U, p A / 2 * mass (ind j.val) (g.cut A) := by
    rw [← Second.sum_load]
    simp only [length,cost,reprice,add_mul,sum_add_distrib]
  rw [he,add_sub_assoc,← sum_sub_distrib]
  unfold affine Pricing.lin
  congr 1
  apply sum_congr rfl
  intro A ha
  rw [twice_passages j (ht A ha).symm]
  ring

/-- One ordinary minimum join detects every violation outside the box
tests. The result is a two-sided equivalence for any minimizing join. -/
theorem separation (ht : ∀ A ∈ U, Disjoint T A)
    (hp : Pricing.box U (fun A => 2 * d A) p) (j : JoinSpace g T) (hj : j.val ⊆ H)
    (hmin : ∀ x : JoinSpace g T, x.val ⊆ H →
      length g T (reprice g l U p) j ≤ length g T (reprice g l U p) x) :
    PriceFeasible g T l U d H ξ p ↔
      ξ + ∑ A ∈ U, p A ≤ length g T (reprice g l U p) j := by
  constructor
  · intro h
    exact le_sub_iff_add_le.mp ((h.2 j hj).trans_eq (affine_eq ht j))
  · intro h
    refine ⟨hp,?_⟩
    intro x hx
    rw [affine_eq ht]
    exact le_sub_iff_add_le.mpr (h.trans (hmin x hx))

theorem weak_dual (ht : ∀ A ∈ U, Disjoint T A)
    (hp : Pricing.box U (fun A => 2 * d A) p) (j : JoinSpace g T) :
    affine g T l U p j ≤ score g l U d j.val := by
  rw [score_eq g l d (fun A ha => (ht A ha).symm) j]
  exact add_le_add le_rfl (Pricing.weak _ hp j)

private def restrict (g : Graph V E) (H : Finset E) : Graph V E :=
  ⟨g.a,fun e => if e ∈ H then g.b e else g.a e⟩

private theorem restrict_cut (g : Graph V E) (H : Finset E) (S : Finset V) :
    (restrict g H).cut S = H ∩ g.cut S := by
  ext e
  by_cases he : e ∈ H <;> simp [Contraction.mem_cut,restrict,he]

private theorem restrict_join (h : Join g T J) (hs : J ⊆ H) :
    Join (restrict g H) T J := by
  intro S
  rw [restrict_cut,← inter_assoc,inter_eq_left.mpr hs,h S]

private theorem restrict_score (hl : ∀ e, 0 ≤ l e) :
    score g l U d (J ∩ H) ≤ score (restrict g H) l U d J := by
  unfold score
  rw [cost_ind,cost_ind]
  apply add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun i _ _ => hl i))
  refine le_of_eq (sum_congr rfl ?_)
  intro S _
  rw [mass_ind,mass_ind,restrict_cut,inter_assoc]

private theorem restrict_free
    (hf : ∀ C ∈ U, ∀ S ⊂ C, S.Nonempty →
      ∃ e ∈ H ∩ g.cut S, g.a e ∈ C ∧ g.b e ∈ C ∧ l e = 0) :
    Contraction.FreeInterior (restrict g H) U l := by
  intro C hc S hs hn
  obtain ⟨e,he,ha,hb,h0⟩ := hf C hc S hs hn
  rw [restrict_cut]
  exact ⟨e,he,ha,by simpa [restrict,(mem_inter.mp he).1] using hb,h0⟩


/-- The restricted minimum is attained, and the same number is the
maximum of the restricted price LP. No optimizer oracle is assumed. -/
theorem restricted_minmax
    (hne : ∀ C ∈ U, C.Nonempty)
    (hlam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hl : ∀ e, 0 ≤ l e)
    (hd : ∀ A ∈ U, 0 ≤ d A)
    (hf : ∀ C ∈ U, ∀ S ⊂ C, S.Nonempty →
      ∃ e ∈ H ∩ g.cut S, g.a e ∈ C ∧ g.b e ∈ C ∧ l e = 0)
    (hj : Join g T J) (hs : J ⊆ H) :
    ∃ K ⊆ H, Join g T K ∧ PriceValue g T l U d H (score g l U d K) ∧
      ∀ L ⊆ H, Join g T L → score g l U d K ≤ score g l U d L := by
  classical
  let G := restrict g H
  letI : Nonempty (JoinSpace G T) := ⟨⟨J,restrict_join hj hs⟩⟩
  obtain ⟨ex⟩ := Contraction.exchange hne hlam ht hl
    (Contraction.lift_of_free hlam (restrict_free hf))
  have hcap : ∀ A ∈ U, 0 ≤ 2 * d A := fun A h => mul_nonneg (by norm_num) (hd A h)
  obtain ⟨j,q,hq,hopt⟩ := Pricing.minmax hcap ex
  let K := j.val ∩ H
  have hk : Join g T K := by
    intro S
    have hh := j.property S
    rw [restrict_cut,← inter_assoc] at hh
    exact hh
  have hprice : PriceFeasible g T l U d H (score g l U d K) q := by
    refine ⟨hq,?_⟩
    intro x hx
    let y : JoinSpace G T := ⟨x.val,restrict_join x.property hx⟩
    have hpass : ∀ A, passages G T A y = passages g T A x := by
      intro A
      change ((x.val ∩ (restrict g H).cut A).card / 2) = _
      rw [restrict_cut,← inter_assoc,inter_eq_left.mpr hx]
      rfl
    have ha : affine G T l U q y = affine g T l U q x := by
      unfold affine Pricing.lin
      simp only [hpass]
      rfl
    rw [← ha]
    refine le_trans (restrict_score hl) ?_
    rw [score_eq G l d (fun A h => (ht A h).symm) j]
    exact hopt y
  refine ⟨K,inter_subset_right,hk,⟨⟨q,hprice⟩,?_⟩,?_⟩
  · intro η r hr
    let k : JoinSpace g T := ⟨K,hk⟩
    exact (hr.2 k inter_subset_right).trans (weak_dual ht hr.1 k)
  · intro L hL hL'
    let m : JoinSpace g T := ⟨L,hL'⟩
    exact (hprice.2 m hL).trans (weak_dual ht hq m)

end PCTSP.Recovery
