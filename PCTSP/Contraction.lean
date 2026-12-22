module

public import PCTSP.Exchange
public import PCTSP.CutParity

@[expose] public section

/-! # Projection and lifting for a family of disjoint contractions -/
namespace PCTSP.Contraction
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {T A C S : Finset V} {x y : Finset E}
  {U D : Finset (Finset V)} {c : E → ℚ}

/-- Distinct contracted blocks are disjoint. -/
def Blocks (D : Finset (Finset V)) : Prop :=
  ∀ C ∈ D, ∀ A ∈ D, A ≠ C → Disjoint C A

/-- A cut respecting the contracted blocks. -/
def Outside (D : Finset (Finset V)) (A : Finset V) : Prop :=
  ∀ C ∈ D, C ⊆ A ∨ Disjoint C A

/-- Vertices not covered by a contracted block. -/
def Uncovered (D : Finset (Finset V)) (v : V) : Prop :=
  ∀ C ∈ D, v ∉ C

private theorem eq_outside
    (he : ∀ e, ¬ (g.a e ∈ C ∧ g.b e ∈ C) → (e ∈ y ↔ e ∈ x))
    (ha : C ⊆ A ∨ Disjoint C A) : n g y A = n g x A := by
  unfold n
  congr 1
  ext e
  rw [mem_inter, mem_inter]
  by_cases h : e ∈ g.cut A
  · have hout : ¬ (g.a e ∈ C ∧ g.b e ∈ C) := by
      rintro ⟨hl,hr⟩
      rcases ha with ha | ha
      · rcases mem_cut.mp h with hh|hh
        · exact hh.2 (ha hr)
        · exact hh.2 (ha hl)
      · rcases mem_cut.mp h with hh|hh
        · exact disjoint_left.mp ha hl hh.1
        · exact disjoint_left.mp ha hr hh.1
    rw [he e hout]
  · simp [h]

def len (c : E → ℚ) (x : Finset E) := ∑ e ∈ x, c e

private theorem length_le (hc : ∀ e, 0 ≤ c e)
    (h : ∀ e ∈ y, e ∈ x ∨ c e = 0) : len c y ≤ len c x := by
  have as_sum (s : Finset E) : len c s = ∑ e, if e ∈ s then c e else 0 := by
    unfold len
    rw [← sum_filter]
    simp
  rw [as_sum, as_sum]
  apply sum_le_sum
  intro e _
  split_ifs with hy hx hx
  · exact le_rfl
  · exact le_of_eq ((h e hy).resolve_left hx)
  · exact hc e
  · exact le_rfl

/-- A partial join can be repaired block by block. The induction preserves
the crossing count of each cut respecting every block, and bounds the
crossing counts of all descendants of any block of degree ≤ 2. -/
theorem lift_blocks (hl : Lift g U c) (hc : ∀ e, 0 ≤ c e)
    (ht : ∀ C ∈ U, Disjoint T C) (hD : Blocks D) (hU : D ⊆ U)
    (he : ∀ C ∈ D, n g x C % 2 = 0)
    (ho : ∀ v, Uncovered D v → n g x {v} % 2 = (T ∩ {v}).card % 2) :
    ∃ y, Join g T y ∧ len c y ≤ len c x ∧
      (∀ A, Outside D A → n g y A = n g x A) ∧
      (∀ C ∈ D, n g x C ≤ 2 → ∀ A ∈ U, A ⊆ C → n g y A ≤ 2) := by
  induction D using Finset.induction_on generalizing x with
  | empty =>
    exact ⟨x,of_singletons (fun v => ho v (by simp [Uncovered])), le_rfl,
      fun _ _ => rfl, by simp⟩
  | @insert C D hC ih =>
    have hCi := mem_insert_self C D
    have hdis (A : Finset V) (ha : A ∈ D) : Disjoint C A :=
      hD C hCi A (mem_insert_of_mem ha) (fun h => hC (h ▸ ha))
    obtain ⟨z,hez,hcost,hpar,hsmall⟩ := hl C (hU hCi) x (he C hCi)
    have hlen : len c z ≤ len c x := by
      apply length_le hc
      intro e hh
      by_cases h : g.a e ∈ C ∧ g.b e ∈ C
      · exact Or.inr (hcost e hh h.1 h.2)
      · exact Or.inl ((hez e h).mp hh)
    have hkeep (A : Finset V) (ha : A ∈ D) : n g z A = n g x A :=
      eq_outside hez (Or.inr (hdis A ha))
    have hz (v : V) (hv : Uncovered D v) :
        n g z {v} % 2 = (T ∩ {v}).card % 2 := by
      by_cases hvC : v ∈ C
      · have hvT := disjoint_right.mp (ht C (hU hCi)) hvC
        rw [hpar v hvC, disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hvT)]
        rfl
      · rw [eq_outside hez (Or.inr (disjoint_singleton_right.mpr hvC))]
        apply ho
        intro A ha
        rcases mem_insert.mp ha with h|h
        · exact h.symm ▸ hvC
        · exact hv A h
    obtain ⟨y,hj,hl',hf,hs⟩ := ih
      (fun A ha B hb => hD A (mem_insert_of_mem ha) B (mem_insert_of_mem hb))
      (fun _ ha => hU (mem_insert_of_mem ha)) (x := z)
      (fun A ha => by rw [hkeep A ha]; exact he A (mem_insert_of_mem ha)) hz
    refine ⟨y,hj,hl'.trans hlen,?_,?_⟩
    · intro A ha
      exact (hf A fun B hb => ha B (mem_insert_of_mem hb)).trans (eq_outside hez (ha C hCi))
    · intro A ha hle B hb hba
      rcases mem_insert.mp ha with h|h
      · subst A
        rw [hf B (fun A ha => Or.inr ((hdis A ha).symm.mono_right hba))]
        exact hsmall hle B hb hba
      · exact hs A h (by rw [hkeep A h]; exact hle) B hb hba


/-! General boundary-preserving repair for arbitrary even quotas. -/
theorem general_lift_blocks (hl : GeneralLift g U c) (hc : ∀ e, 0 ≤ c e)
    (ht : ∀ C ∈ U, Disjoint T C) (hD : Blocks D) (hU : D ⊆ U)
    (he : ∀ C ∈ D, n g x C % 2 = 0)
    (ho : ∀ v, Uncovered D v → n g x {v} % 2 = (T ∩ {v}).card % 2) :
    ∃ y, Join g T y ∧ len c y ≤ len c x ∧
      (∀ A, Outside D A → n g y A = n g x A) ∧
      (∀ C ∈ D, ∀ A ∈ U, A ⊆ C → n g y A ≤ n g x C) := by
  induction D using Finset.induction_on generalizing x with
  | empty =>
    exact ⟨x,of_singletons (fun v => ho v (by simp [Uncovered])), le_rfl,
      fun _ _ => rfl, by simp⟩
  | @insert C D hC ih =>
    have hCi := mem_insert_self C D
    have hdis (A : Finset V) (ha : A ∈ D) : Disjoint C A :=
      hD C hCi A (mem_insert_of_mem ha) (fun h => hC (h ▸ ha))
    obtain ⟨z,hez,hcost,hpar,hsmall⟩ := hl C (hU hCi) x (he C hCi)
    have hlen : len c z ≤ len c x := by
      apply length_le hc
      intro e hh
      by_cases h : g.a e ∈ C ∧ g.b e ∈ C
      · exact Or.inr (hcost e hh h.1 h.2)
      · exact Or.inl ((hez e h).mp hh)
    have hkeep (A : Finset V) (ha : A ∈ D) : n g z A = n g x A :=
      eq_outside hez (Or.inr (hdis A ha))
    have hz (v : V) (hv : Uncovered D v) :
        n g z {v} % 2 = (T ∩ {v}).card % 2 := by
      by_cases hvC : v ∈ C
      · have hvT := disjoint_right.mp (ht C (hU hCi)) hvC
        rw [hpar v hvC, disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hvT)]
        rfl
      · rw [eq_outside hez (Or.inr (disjoint_singleton_right.mpr hvC))]
        apply ho
        intro A ha
        rcases mem_insert.mp ha with h|h
        · exact h.symm ▸ hvC
        · exact hv A h
    obtain ⟨y,hj,hl',hf,hs⟩ := ih
      (fun A ha B hb => hD A (mem_insert_of_mem ha) B (mem_insert_of_mem hb))
      (fun _ ha => hU (mem_insert_of_mem ha)) (x := z)
      (fun A ha => by rw [hkeep A ha]; exact he A (mem_insert_of_mem ha)) hz
    refine ⟨y,hj,hl'.trans hlen,?_,?_⟩
    · intro A ha
      exact (hf A fun B hb => ha B (mem_insert_of_mem hb)).trans (eq_outside hez (ha C hCi))
    · intro A ha B hb hba
      rcases mem_insert.mp ha with h|h
      · subst A
        rw [hf B (fun A ha => Or.inr ((hdis A ha).symm.mono_right hba))]
        exact hsmall B hb hba
      · rw [← hkeep A h]
        exact hs A h B hb hba


/-- Vertex labels in the contraction are blocks, or singletons of
vertices outside all the blocks. -/
def block (D : Finset (Finset V)) (v : V) :=
  insert v ((D.filter (fun C => v ∈ C)).biUnion id)

section partition
omit [DecidableEq E] [Fintype E]

private theorem block_eq {v : V} (hD : Blocks D) (hC : C ∈ D) (hv : v ∈ C) :
    block D v = C := by
  apply Subset.antisymm
  · intro w hw
    rcases mem_insert.mp hw with hh|hh
    · exact hh.symm ▸ hv
    obtain ⟨A,hA,hwa⟩ := mem_biUnion.mp hh
    obtain ⟨ha,hv'⟩ := mem_filter.mp hA
    by_cases h : A = C
    · subst A
      exact hwa
    exact (disjoint_left.mp (hD C hC A ha h) hv hv').elim
  · intro w hw
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨hC,hv⟩,hw⟩)

private theorem block_singleton {v : V} (h : Uncovered D v) :
    block D v = {v} := by
  have he : D.filter (fun C => v ∈ C) = ∅ := by
    ext C
    simp
    exact h C
  simp [block,he]

private theorem mem_block {v u : V} (hD : Blocks D) :
    block D v = block D u ↔ v ∈ block D u := by
  constructor
  · intro h
    rw [← h]
    exact mem_insert_self _ _
  · intro hv
    by_cases h : Uncovered D u
    · rw [block_singleton h, mem_singleton] at hv
      rw [hv]
    unfold Uncovered at h
    push_neg at h
    obtain ⟨C,hC,hu⟩ := h
    rw [block_eq hD hC hu] at hv ⊢
    exact block_eq hD hC hv

private theorem shared {v u : V} (hD : Blocks D) (ha : Outside D A)
    (h : block D v = block D u) (hv : v ∈ A) : u ∈ A := by
  have hu := (mem_block hD).mp h.symm
  by_cases hh : Uncovered D v
  · rw [block_singleton hh,mem_singleton] at hu
    exact hu.symm ▸ hv
  unfold Uncovered at hh
  push_neg at hh
  obtain ⟨C,hC,hv'⟩ := hh
  rw [block_eq hD hC hv'] at hu
  exact ((ha C hC).resolve_right (fun hd => disjoint_left.mp hd hv' hv)) hu

end partition

def proj (g : Graph V E) (D : Finset (Finset V)) (x : Finset E) :=
  x.filter fun e => block D (g.a e) ≠ block D (g.b e)

private theorem proj_keep (hD : Blocks D) (ha : Outside D A) :
    n g (proj g D x) A = n g x A := by
  unfold n
  congr 1
  ext e
  rw [mem_inter, mem_inter, proj, mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hx,he⟩
    refine ⟨⟨hx,?_⟩,he⟩
    intro h
    rcases mem_cut.mp he with hh|hh
    · exact hh.2 (shared hD ha h hh.1)
    · exact hh.2 (shared hD ha h.symm hh.1)

def d (g : Graph V E) (D : Finset (Finset V)) (x : Finset E) :=
  Exchange.deg (block D ∘ g.a) (block D ∘ g.b) x

theorem d_proj (hD : Blocks D) (ha : ∃ v, block D v = A) :
    d g D (proj g D x) A = n g x A := by
  obtain ⟨u,rfl⟩ := ha
  unfold d Exchange.deg n
  congr 1
  ext e
  simp only [mem_filter,proj, Function.comp_apply,mem_inter,mem_cut,← mem_block hD]
  by_cases hl : block D (g.a e) = block D u <;>
    by_cases hr : block D (g.b e) = block D u <;> simp [hl,hr,Ne.symm]

omit [DecidableEq E] [Fintype E] in
private theorem d_zero (ha : ¬∃ v, block D v = A) : d g D x A = 0 := by
  have hh (v : V) : block D v ≠ A := fun h => ha ⟨v,h⟩
  simp [d,Exchange.deg,hh]

private theorem d_proj_parity (hD : Blocks D) (hx : Join g T x) (hy : Join g T y) (A : Finset V) :
    d g D (proj g D x) A % 2 = d g D (proj g D y) A % 2 := by
  by_cases h : ∃ v, block D v = A
  · rw [d_proj hD h, d_proj hD h, hx A, hy A]
  · rw [d_zero h, d_zero h]

omit [DecidableEq E] [Fintype E] in
theorem Blocks.outside (hD : Blocks D) (ha : A ∈ D) : Outside D A := by
  intro B hb
  by_cases h : A = B
  · subst A
    exact Or.inl (Subset.refl _)
  · exact Or.inr (hD B hb A ha h)

omit [DecidableEq E] [Fintype E] in
private theorem block_exists (hD : Blocks D) (hne : ∀ A ∈ D, A.Nonempty)
    (ha : A ∈ D) : ∃ v, block D v = A := by
  obtain ⟨v,hv⟩ := hne A ha
  exact ⟨v,block_eq hD ha hv⟩

theorem join_even (h : Join g T x) (ht : Disjoint T A) : n g x A % 2 = 0 := by
  rw [h A, disjoint_iff_inter_eq_empty.mp ht]
  rfl

private theorem lift_proj (hl : Lift g U c) (hc : ∀ e, 0 ≤ c e)
    (ht : ∀ A ∈ U, Disjoint T A) (hD : Blocks D) (hU : D ⊆ U)
    (hne : ∀ A ∈ D, A.Nonempty) (hx : Join g T x) (hfix : proj g D y = y)
    (hp : ∀ A, d g D y A % 2 = d g D (proj g D x) A % 2) :
    ∃ z, Join g T z ∧ len c z ≤ len c y ∧
      (∀ A, Outside D A → n g z A = n g y A) ∧
      (∀ A ∈ D, d g D y A ≤ 2 → ∀ B ∈ U, B ⊆ A → n g z B ≤ 2) := by
  have he (A : Finset V) (ha : ∃ v, block D v = A) :
      d g D y A = n g y A :=
    (congrArg (fun z => d g D z A) hfix.symm).trans (d_proj hD ha)
  have parity (A : Finset V) (ha : ∃ v, block D v = A) :
      n g y A % 2 = n g x A % 2 := by
    rw [← he A ha, hp A, d_proj hD ha]
  obtain ⟨z,hz,hcost,heq,hs⟩ := lift_blocks hl hc ht hD hU (x := y)
    (fun A ha => (parity A (block_exists hD hne ha)).trans (join_even hx (ht A (hU ha))))
    (fun v hv => (parity _ ⟨v,block_singleton hv⟩).trans (hx _))
  exact ⟨z,hz,hcost,heq,fun A ha h => hs A ha (by rw [← he A (block_exists hD hne ha)]; exact h)⟩

/-- Reroute inside a single block. -/
theorem repair (hl : Lift g U c) (hc : ∀ e, 0 ≤ c e)
    (ht : ∀ A ∈ U, Disjoint T A) (hC : C ∈ U)
    (hx : Join g T x) (hle : n g x C ≤ 2) :
    ∃ z, Join g T z ∧ len c z ≤ len c x ∧
      (∀ A, C ⊆ A ∨ Disjoint C A → n g z A = n g x A) ∧
      (∀ B ∈ U, B ⊆ C → n g z B ≤ 2) := by
  have hD : Blocks {C} := by simp [Blocks]
  obtain ⟨z,hz,hl',hf,hs⟩ := lift_blocks hl hc ht hD (singleton_subset_iff.mpr hC) (x := x)
    (by simpa using join_even hx (ht C hC)) (fun v _ => hx {v})
  exact ⟨z,hz,hl',fun A ha => hf A (by simpa [Outside]),hs C (mem_singleton_self C) hle⟩

private theorem conserve_count {z b : Finset E}
    (h : ∀ e, (if e ∈ z then 1 else 0 : ℕ) + (if e ∈ y then 1 else 0) =
      (if e ∈ x then 1 else 0) + (if e ∈ b then 1 else 0)) :
    n g z A + n g y A = n g x A + n g b A := by
  let f : E → ℚ := fun e => if e ∈ g.cut A then 1 else 0
  have hsum (s : Finset E) : (∑ e ∈ s, f e) = (n g s A : ℚ) := by
    simp [f,n,Finset.sum_boole]
  have hc := Exchange.total_exchange f h
  simp only [hsum] at hc
  exact_mod_cast hc


/-- Contract the disjoint blocks, exchange one passage at C, and lift
both outputs. Cuts that respect the partition conserve total crossings
*simultaneously*. Restricting every block other than C gives the
admissibility guarantees needed in the pricing induction. -/
theorem switch {b : Finset E} (hl : Lift g U c) (hc : ∀ e, 0 ≤ c e)
    (ht : ∀ A ∈ U, Disjoint T A) (hD : Blocks D) (hU : D ⊆ U)
    (hne : ∀ A ∈ D, A.Nonempty) (hC : C ∈ D)
    (hx : Join g T x) (hb : Join g T b)
    (hxC : 2 ≤ n g x C) (hbC : n g b C = 0)
    (hsmall : ∀ A ∈ D, A ≠ C → n g x A ≤ 2 ∧ n g b A ≤ 2) :
    ∃ z y : Finset E, Join g T z ∧ Join g T y ∧
      len c z + len c y ≤ len c x + len c b ∧
      n g z C = 2 ∧ n g y C + 2 = n g x C ∧
      (∀ A, Outside D A → n g z A + n g y A = n g x A + n g b A) ∧
      (∀ A ∈ D, ∀ B ∈ U, B ⊆ A → n g z B ≤ 2) ∧
      (∀ A ∈ D, A ≠ C → ∀ B ∈ U, B ⊆ A → n g y B ≤ 2) := by
  have hd (s : Finset E) (A : Finset V) (ha : A ∈ D) :
      d g D (proj g D s) A = n g s A :=
    d_proj hD (block_exists hD hne ha)
  have hdistinct (e : E) (he : e ∈ proj g D x ∪ proj g D b) :
      (block D ∘ g.a) e ≠ (block D ∘ g.b) e := by
    rcases mem_union.mp he with h|h <;> exact (mem_filter.mp h).2
  obtain ⟨z₀,y₀,hzC,hyC,hp,hs,hcons⟩ :=
    Exchange.separate (proj g D x) (proj g D b) hdistinct C
      ((hd b C hC).trans hbC) (hxC.trans_eq (hd x C hC).symm)
      (d_proj_parity hD hx hb)
  change d g D z₀ C = 2 at hzC
  change d g D y₀ C + 2 = d g D (proj g D x) C at hyC
  have hproj (s : Finset E) (hs : s ⊆ z₀ ∪ y₀) : proj g D s = s := by
    apply filter_true_of_mem
    intro e he
    apply hdistinct
    by_contra hn
    rw [mem_union, not_or] at hn
    have hh := hcons e
    rw [ite_eq_right hn.1, ite_eq_right hn.2] at hh
    rcases mem_union.mp (hs he) with h|h
    · rw [ite_eq_left h] at hh
      omega
    · rw [ite_eq_left h] at hh
      omega
  have pz := hproj z₀ subset_union_left
  have py := hproj y₀ subset_union_right
  obtain ⟨z,hz,hzc,hzf,hzs⟩ := lift_proj hl hc ht hD hU hne hx pz (fun A => (hp A).1)
  obtain ⟨y,hy,hyc,hyf,hys⟩ := lift_proj hl hc ht hD hU hne hx py (fun A => (hp A).2)
  have hs' (A : Finset V) (ha : A ∈ D) (hne : A ≠ C) :
      d g D z₀ A ≤ 2 ∧ d g D y₀ A ≤ 2 :=
    hs A ((hd x A ha).trans_le (hsmall A ha hne).1)
      ((hd b A ha).trans_le (hsmall A ha hne).2)
  refine ⟨z,y,hz,hy,?_,?_,?_,?_,?_,?_⟩
  · have hcost (s : Finset E) : len c (proj g D s) ≤ len c s :=
      length_le hc fun _ h => Or.inl (mem_filter.mp h).1
    exact (add_le_add hzc hyc).trans
      ((Exchange.total_exchange c hcons).trans_le (add_le_add (hcost x) (hcost b)))
  · rw [hzf C (hD.outside hC), ← hd z₀ C hC, pz, hzC]
  · rw [hyf C (hD.outside hC), ← hd y₀ C hC, py, hyC, hd x C hC]
  · intro A ha
    rw [hzf A ha, hyf A ha, conserve_count hcons, proj_keep hD ha, proj_keep hD ha]
  · intro A ha
    apply hzs A ha
    by_cases h : A = C
    · exact h.symm ▸ hzC.le
    · exact (hs' A ha h).1
  · exact fun A ha h => hys A ha (hs' A ha h).2

end PCTSP.Contraction

