module

public import PCTSP.RuntimeCompactTapeSpecV8

@[expose] public section

/-! Edges in a tape that do not encode live mathematical edge labels may
be padded by zero-weight loops. They cannot change any odd cut and can
be discarded from the exact native output without raising its cost. -/
namespace PCTSP.RuntimeEdgePadding
open Finset Model
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [DecidableEq F] [Fintype F]
variable (g : Graph V E) (G : Graph V F) (f : E ↪ F)
set_option linter.unusedSectionVars false

def pull (I : Finset F) : Finset E := univ.filter (fun e => f e ∈ I)

theorem cut_map (ha : ∀ e, G.a (f e) = g.a e) (hb : ∀ e, G.b (f e) = g.b e)
    (loops : ∀ j ∉ (univ : Finset E).map f, G.a j = G.b j) (S : Finset V) :
    G.cut S = (g.cut S).map f := by
  ext j
  constructor
  · intro hj
    have hr : j ∈ (univ : Finset E).map f := by
      by_contra hn
      simpa [Graph.cut,loops j hn] using hj
    obtain ⟨e,he,rfl⟩ := mem_map.mp hr
    exact mem_map.mpr ⟨e,by simpa [Graph.cut,ha,hb] using hj,rfl⟩
  · rintro hj
    obtain ⟨e,he,rfl⟩ := mem_map.mp hj
    simpa [Graph.cut,ha,hb] using he

theorem feas_of_pad {z : E → ℚ} {w : F → ℚ} {T : Finset V}
    (cutEq : ∀ S, G.cut S = (g.cut S).map f)
    (same : ∀ e, w (f e) = z e) (hw : ∀ e, 0 ≤ w e)
    (hz : EJ.Feas g T z) : EJ.Feas G T w := by
  refine ⟨hw,?_⟩
  intro S hs
  rw [cutEq, mass, sum_map]
  simpa only [same,mass] using hz.2 S hs

theorem join_pull {I : Finset F} {T : Finset V}
    (cutEq : ∀ S, G.cut S = (g.cut S).map f) (hi : Join G T I) :
    Join g T (pull f I) := by
  intro S
  have he : (pull f I ∩ g.cut S).map f = I ∩ G.cut S := by
    rw [cutEq]
    ext x
    constructor
    · intro hx
      obtain ⟨e,he,rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp he).1).2,
        mem_map.mpr ⟨e,(mem_inter.mp he).2,rfl⟩⟩
    · intro hx
      obtain ⟨e,he,rfl⟩ := mem_map.mp ((mem_inter.mp hx).2)
      exact mem_map.mpr ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hx).1⟩,he⟩,rfl⟩
  rw [← card_map f,he,hi]

theorem fractional_cost {z c : E → ℚ} {w d : F → ℚ}
    (same : ∀ e, w (f e) = z e) (csame : ∀ e, d (f e) = c e)
    (padded : ∀ j ∉ (univ : Finset E).map f, w j = 0) : cost d w = cost c z := by
  unfold cost
  calc
    _ = ∑ j ∈ (univ : Finset E).map f, d j*w j := by
      symm
      exact sum_subset (subset_univ _) (fun j _ hj => by rw [padded j hj,mul_zero])
    _ = _ := by rw [sum_map]; simp [same,csame]

theorem pull_cost {c : E → ℚ} {d : F → ℚ} {I : Finset F}
    (csame : ∀ e, d (f e) = c e) (hn : ∀ e, 0 ≤ d e) :
    cost c (ind (pull f I)) ≤ cost d (ind I) := by
  rw [cost_ind,cost_ind]
  have hsub : (pull f I).map f ⊆ I := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp he).2
  calc
    _ = ∑ j ∈ (pull f I).map f, d j := by rw [sum_map]; simp [csame]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hn e)

theorem solve_pull {z c : E → ℚ} {w d : F → ℚ} {I : Finset F} {T : Finset V}
    (cutEq : ∀ S, G.cut S = (g.cut S).map f)
    (same : ∀ e, w (f e) = z e) (csame : ∀ e, d (f e) = c e)
    (padded : ∀ j ∉ (univ : Finset E).map f, w j = 0)
    (hn : ∀ e, 0 ≤ d e) (hi : Join G T I) (hc : cost d (ind I) ≤ cost d w) :
    Join g T (pull f I) ∧ cost c (ind (pull f I)) ≤ cost c z := by
  exact ⟨join_pull g G f cutEq hi,(pull_cost f csame hn).trans (hc.trans (fractional_cost f same csame padded).le)⟩

#print axioms cut_map
#print axioms solve_pull
end PCTSP.RuntimeEdgePadding
