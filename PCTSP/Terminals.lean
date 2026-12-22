module

public import PCTSP.CutParity

@[expose] public section

namespace PCTSP.Model
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] {g : Graph V E}

theorem terminals {B : Finset E} {K : Finset V} (hs : ∀ e ∈ B, g.a e ∈ K ∧ g.b e ∈ K) :
    ∃ T ⊆ K, ∀ S : Finset V, (B ∩ g.cut S).card % 2 = (T ∩ S).card % 2 := by
  let T := K.filter fun v => Contraction.n g B {v} % 2 = 1
  refine ⟨T,filter_subset _ _,Contraction.of_singletons ?_⟩
  intro v
  by_cases hv : v ∈ T
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hv)]
    exact (mem_filter.mp hv).2
  rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hv),card_empty]
  by_cases hk : v ∈ K
  · have hn : Contraction.n g B {v} % 2 ≠ 1 := fun h => hv (mem_filter.mpr ⟨hk,h⟩)
    omega
  · have hz : B ∩ g.cut {v} = ∅ := by
      ext e
      by_cases he : e ∈ B
      · have ha : g.a e ≠ v := fun h => hk (h ▸ (hs e he).1)
        have hb : g.b e ≠ v := fun h => hk (h ▸ (hs e he).2)
        simp [Graph.cut,ha,hb]
      · simp [he]
    simp [Contraction.n,hz]

end PCTSP.Model
