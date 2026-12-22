module

public import PCTSP.RoutingConnectionV13

@[expose] public section

/-! A bounded list of centres for a union of prescribed walks. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}

variable {δ : ℚ}

def covers (d : V → V → ℚ) (δ : ℚ) (C W : Finset V) :=
  ∀ x ∈ W, ∃ b ∈ C, d x b ≤ δ

theorem travel_nn (hd : Split.Metric d) (m : V × V → ℕ) : 0 ≤ travel d m :=
  bill_nonneg hd univ m

theorem cover_aux (hd : Split.Metric d) (hδ : 0 ≤ δ)
    (w : Walk (pairs V) s t W n) :
    ∃ C ⊆ W, covers d δ C W ∧ ∃ b ∈ C,
      C.card * δ + d s b ≤ travel d n + δ ∧
      (C.card = 1 ∨ C.card * δ + d s b < travel d n + δ) := by
  induction w with
  | stay a =>
    refine ⟨{a},Subset.rfl,?_,a,mem_singleton_self _,?_,Or.inl (card_singleton _)⟩
    · simpa [covers,hd.self]
    · simp [hd.self,travel,cost,counts]
  | @step a u t e X m adj _ ih =>
    obtain ⟨C,hC,hcov,b,hb,hbnd,hlt⟩ := ih
    have hc : travel d (unitEdge e + m) = d a u + travel d m := by
      obtain ⟨x,y⟩ := e
      rw [travel_add,travel_unit]
      simp [Adj,pairs] at adj
      rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · rw [hd.symm]
    rw [hc]
    by_cases h : d a b ≤ δ
    · refine ⟨C,hC.trans (subset_insert _ _),?_,b,hb,by linarith [hd.tri a u b],?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact ⟨b,hb,h⟩
        · exact hcov _ hx
      · exact hlt.imp_right (fun ht => by linarith [hd.tri a u b])
    · have hsize : ((insert a C).card : ℚ) ≤ C.card + (1:ℚ) := by
        exact_mod_cast card_insert_le a C
      have hh := mul_le_mul_of_nonneg_right hsize hδ
      have hh' : (insert a C).card * δ + d a a < d a u + travel d m + δ := by
        rw [hd.self]
        linarith [hd.tri a u b]
      refine ⟨insert a C,insert_subset_insert a hC,?_,a,mem_insert_self _ _,hh'.le,Or.inr hh'⟩
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨x,mem_insert_self _ _,by rwa [hd.self]⟩
      · obtain ⟨b',hb',hd'⟩ := hcov _ hx
        exact ⟨b',mem_insert_of_mem hb',hd'⟩

theorem bounded_cover (hd : Split.Metric d) (hδ : 0 ≤ δ) {ps : List (V × V)}
    (p : Paths (pairs V) ps W n) (h : ℕ) (hb : travel d n ≤ (h+1 : ℚ) * δ) :
    ∃ C ⊆ W, covers d δ C W ∧ C.card ≤ ps.length * (h+2) := by
  induction p with
  | nil => exact ⟨∅,Subset.rfl,by simp [covers],by simp⟩
  | @cons a b X Y u v ps walk _ ih =>
    rw [travel_add] at hb
    obtain ⟨B,hB,hcov,hsize⟩ := ih (by linarith [travel_nn hd u])
    obtain ⟨C,hC,hc,x,_,_,hx⟩ := cover_aux hd hδ (orient walk)
    have hcard : C.card ≤ h+2 := by
      rcases hx with hx|hx
      · omega
      by_contra! hbad
      have hbad' : (h:ℚ)+2 ≤ C.card := by exact_mod_cast hbad.le
      linarith [mul_le_mul_of_nonneg_right hbad' hδ,hd.nonneg a x,travel_nn hd v]
    refine ⟨C ∪ B,union_subset_union hC hB,?_,?_⟩
    · intro z hz
      rcases mem_union.mp hz with h1|h2
      · obtain ⟨w,hw,hv⟩ := hc _ h1
        exact ⟨w,mem_union_left _ hw,hv⟩
      · obtain ⟨w,hw,hv⟩ := hcov _ h2
        exact ⟨w,mem_union_right _ hw,hv⟩
    · rw [List.length_cons,Nat.succ_mul,add_comm]
      exact (card_union_le _ _).trans (Nat.add_le_add hcard hsize)


def region (d : V → V → ℚ) (C : Finset V) (r : V × V) :=
  univ.filter fun x => ∃ c ∈ C, d x c ≤ pairCost d r

/-- The budget used by the comparison need never be supplied to the algorithm.
Round the radius down to the largest attainable distance. -/
theorem separator (hd : Split.Metric d) (hδ : 0 ≤ δ) {ps : List (V × V)}
    (p : Paths (pairs V) ps W n) (h : ℕ) (hb : travel d n ≤ (h+1 : ℚ) * δ)
    (hw : W.Nonempty) {Y : Finset V} (hfar : ∀ x ∈ W, ∀ y ∈ Y, δ < d y x) :
    ∃ C : Finset V, ∃ r : V × V,
      C.card ≤ ps.length * (h+2) ∧ W ⊆ region d C r ∧ Disjoint Y (region d C r) := by
  obtain ⟨C,hC,hcov,hsize⟩ := bounded_cover hd hδ p h hb
  let R := univ.filter fun e => pairCost d e ≤ δ
  obtain ⟨s,_⟩ := hw
  have hr : R.Nonempty := ⟨(s,s),mem_filter.mpr ⟨mem_univ _,(hd.self s).le.trans hδ⟩⟩
  obtain ⟨r,hr,hm⟩ := exists_max_image R (pairCost d) hr
  have hr' := (mem_filter.mp hr).2
  refine ⟨C,r,hsize,?_,disjoint_left.mpr ?_⟩
  · intro x hx
    obtain ⟨c,hc,hdc⟩ := hcov _ hx
    exact mem_filter.mpr ⟨mem_univ _,c,hc,hm (x,c) (mem_filter.mpr ⟨mem_univ _,hdc⟩)⟩
  · intro y hy hy'
    obtain ⟨c,hc,hc'⟩ := (mem_filter.mp hy').2
    exact (hfar _ (hC hc) _ hy).not_ge (hc'.trans hr')

end PCTSP.RoutingReduction
