module

public import PCTSP.Contraction
public import PCTSP.Pricing
public import PCTSP.Joins

@[expose] public section

/-! # The combinatorial exchange hypotheses of the pricing theorem -/
namespace PCTSP.Contraction
open Finset
open Model (JoinSpace passages length)
open Pricing (closed waived)
variable {V E : Type} [DecidableEq V]
  {T A C : Finset V} {U R : Finset (Finset V)}

/-- Descendants in the laminar family, including the region itself. -/
def desc (U : Finset (Finset V)) (C : Finset V) := U.filter (· ⊆ C)

private theorem self (hC : C ∈ U) : C ∈ desc U C := mem_filter.mpr ⟨hC,Subset.refl _⟩

private theorem nested (U : Finset (Finset V)) (C : Finset V) :
    closed (desc U) (desc U C) := by
  intro A hA B hB
  have ⟨hu,hba⟩ := mem_filter.mp hB
  exact mem_filter.mpr ⟨hu,hba.trans (mem_filter.mp hA).2⟩

private theorem smaller (hC : C ∈ U) (ha : A ∈ desc U C) (hne : A ≠ C) :
    (desc U A).card < (desc U C).card := by
  apply card_lt_card
  refine ⟨nested U C A ha, fun h => ?_⟩
  exact hne (Subset.antisymm (mem_filter.mp ha).2 (mem_filter.mp (h (self hC))).2)

variable (hlam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)

include hlam in
private theorem compat (hC : C ∈ U) (ha : A ∈ U) (h : A ∉ desc U C) :
    C ⊆ A ∨ Disjoint C A := by
  rcases hlam C hC A ha with h'|h'|h'
  · exact Or.inl h'
  · exact (h (mem_filter.mpr ⟨ha,h'⟩)).elim
  · exact Or.inr h'

include hlam in
private theorem avoid (hC : C ∈ U) (hr : R ⊆ U) (hrc : closed (desc U) R)
    (hd : Disjoint R (desc U C)) (ha : A ∈ R) : Disjoint C A := by
  have h := compat hlam hC (hr ha) (disjoint_left.mp hd ha)
  exact h.resolve_left fun h' => disjoint_left.mp hd (hrc A ha (mem_filter.mpr ⟨hC,h'⟩)) (self hC)

include hlam in
private theorem chains (hne : ∀ C ∈ U, C.Nonempty) (hC : C ∈ U) (ha : A ∈ U)
    (B : Finset V) (hb : B ∈ desc U C) (hb' : B ∈ desc U A) :
    C ∈ desc U A ∨ A ∈ desc U C := by
  rcases hlam C hC A ha with h|h|h
  · exact Or.inl (mem_filter.mpr ⟨hC,h⟩)
  · exact Or.inr (mem_filter.mpr ⟨ha,h⟩)
  · obtain ⟨v,hv⟩ := hne B (mem_filter.mp hb).1
    exact (disjoint_left.mp h ((mem_filter.mp hb).2 hv) ((mem_filter.mp hb').2 hv)).elim

/- Only inclusion-maximal old restrictions are contracted; all smaller
ones are restored at no additional charge by the lift. -/
include hlam in
private theorem choose_blocks (hC : C ∈ U) (hr : R ⊆ U) (hrc : closed (desc U) R)
    (hd : Disjoint R (desc U C)) :
    ∃ D : Finset (Finset V), Blocks D ∧ D ⊆ U ∧ C ∈ D ∧
      (∀ B ∈ D, B ≠ C → B ∈ R) ∧
      (∀ A ∈ R, ∃ B ∈ D, B ≠ C ∧ A ⊆ B) ∧
      (∀ A ∈ U, A ∉ R → A ∉ desc U C → Outside D A) := by
  classical
  let M := R.filter fun B => ∀ A ∈ R, B ⊆ A → A = B
  have hmr : M ⊆ R := filter_subset _ _
  have choose (A : Finset V) (ha : A ∈ R) : ∃ B ∈ M, A ⊆ B := by
    let F := R.filter (A ⊆ ·)
    obtain ⟨B,hb,hmax⟩ := F.exists_max_image Finset.card ⟨A,mem_filter.mpr ⟨ha,Subset.refl _⟩⟩
    obtain ⟨hbr,hab⟩ := mem_filter.mp hb
    refine ⟨B,mem_filter.mpr ⟨hbr,?_⟩,hab⟩
    intro W hw hbw
    exact (eq_of_subset_of_card_le hbw (hmax W (mem_filter.mpr ⟨hw,hab.trans hbw⟩))).symm
  have hdis (A : Finset V) (ha : A ∈ M) : Disjoint C A :=
    avoid hlam hC hr hrc hd (hmr ha)
  refine ⟨insert C M,?_,insert_subset hC (hmr.trans hr),mem_insert_self _ _,?_,?_,?_⟩
  · intro A ha B hb hne
    rcases mem_insert.mp ha with h|h
    · subst A
      exact hdis B ((mem_insert.mp hb).resolve_left hne)
    rcases mem_insert.mp hb with hh|hh
    · subst B
      exact (hdis A h).symm
    rcases hlam A (hr (hmr h)) B (hr (hmr hh)) with hab|hab|hab
    · exact (hne ((mem_filter.mp h).2 B (hmr hh) hab)).elim
    · exact (hne ((mem_filter.mp hh).2 A (hmr h) hab).symm).elim
    · exact hab
  · exact fun _ hb hne => hmr ((mem_insert.mp hb).resolve_left hne)
  · intro A ha
    obtain ⟨B,hb,hab⟩ := choose A ha
    refine ⟨B,mem_insert_of_mem hb,?_,hab⟩
    intro h
    subst B
    exact disjoint_left.mp hd (hmr hb) (self hC)
  · intro A ha har hac B hb
    rcases mem_insert.mp hb with h|h
    · subst B
      exact compat hlam hC ha hac
    · exact compat hlam (hr (hmr h)) ha (fun h' => har (hrc B (hmr h) h'))

variable [DecidableEq E] [Fintype E] {g : Graph V E} {c : E → ℚ}

private theorem n_pass (j : JoinSpace g T) (ht : Disjoint T A) :
    n g j.val A = 2 * passages g T A j := by
  have h := join_even (x := j.val) (g := g) j.property ht
  change n g j.val A = 2 * (n g j.val A / 2)
  omega

private theorem len_eq (c : E → ℚ) (j : JoinSpace g T) :
    length g T c j = len c j.val := Model.cost_ind c j.val

/-- The two exchange properties used in the pricing argument are consequences
of laminarity, nonnegative lengths and the single-region lifting lemma. -/
theorem exchange (hne : ∀ C ∈ U, C.Nonempty)
    (hLam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hc : ∀ e, 0 ≤ c e) (hl : Lift g U c) :
    Nonempty (Pricing.Exchange U (passages g T) (length g T c)) := by
  refine ⟨⟨desc U, fun _ _ => filter_subset _ _, fun _ h => self h,
    fun C _ => nested U C, fun _ h _ => smaller h, fun _ h _ => chains hLam hne h, ?_, ?_⟩⟩
  · intro C hC R hr hrc hd x hx hxC
    have hnx := n_pass x (ht C hC)
    obtain ⟨z,hz,hcost,hkeep,hsmall⟩ :=
      repair hl hc ht hC (x := x.val) x.property (by omega)
    let j : JoinSpace g T := ⟨z,hz⟩
    have he (A : Finset V) (ha : C ⊆ A ∨ Disjoint C A) :
        passages g T A j = passages g T A x :=
      congrArg (· / 2) (hkeep A ha)
    refine ⟨j,?_,?_,?_,?_⟩
    · intro A ha
      rw [he A (Or.inr (avoid hLam hC hr hrc hd ha))]
      exact hx A ha
    · intro A ha
      obtain ⟨ha',hac⟩ := mem_filter.mp ha
      have := hsmall A ha' hac
      change n g z A / 2 ≤ 1
      omega
    · rw [len_eq, len_eq]
      exact hcost
    · exact fun A ha _ hac => (he A (compat hLam hC ha hac)).le
  · intro C hC R hr hrc hd x b hx hb hxC hbC
    obtain ⟨D,hD,hU,hi,hrest,hcover,hout⟩ := choose_blocks hLam hC hr hrc hd
    have hnx := n_pass x (ht C hC)
    have hnb := n_pass b (ht C hC)
    have hsmall (A : Finset V) (ha : A ∈ D) (hne : A ≠ C) :
        n g x.val A ≤ 2 ∧ n g b.val A ≤ 2 := by
      have hx' := hx A (hrest A ha hne)
      have hb' := hb A (hrest A ha hne)
      rw [n_pass x (ht A (hU ha)), n_pass b (ht A (hU ha))]
      omega
    obtain ⟨z,y,hz,hy,hcost,_,hyC,hkeep,hzs,hys⟩ :=
      switch hl hc ht hD hU (fun A ha => hne A (hU ha)) hi
        (x := x.val) (b := b.val) x.property b.property (by omega) (by omega) hsmall
    let j : JoinSpace g T := ⟨z,hz⟩
    let q : JoinSpace g T := ⟨y,hy⟩
    refine ⟨j,q,?_,?_,?_,?_,?_,?_⟩
    · intro A ha
      obtain ⟨B,hB,_,hab⟩ := hcover A ha
      have := hzs B hB A (hr ha) hab
      change n g z A / 2 ≤ 1
      omega
    · intro A ha
      obtain ⟨ha',hac⟩ := mem_filter.mp ha
      have := hzs C hi A ha' hac
      change n g z A / 2 ≤ 1
      omega
    · intro A ha
      obtain ⟨B,hB,hbc,hab⟩ := hcover A ha
      have := hys B hB hbc A (hr ha) hab
      change n g y A / 2 ≤ 1
      omega
    · change n g y C / 2 + 1 = n g x.val C / 2
      omega
    · rw [len_eq, len_eq, len_eq, len_eq]
      exact hcost
    · intro A ha har hac
      have he := hkeep A (hout A ha har hac)
      change n g j.val A + n g q.val A = _ at he
      rw [n_pass j (ht A ha),n_pass q (ht A ha),n_pass x (ht A ha),n_pass b (ht A ha)] at he
      omega

end PCTSP.Contraction
