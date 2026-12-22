module

public import PCTSP.RuntimeRestorePruneV9
public import PCTSP.QuotaCompleteV6

@[expose] public section

/-! The exact native forest parity repair satisfies the general descendant
bound, not just the original hard-coded degree cap of two. -/
namespace PCTSP.RuntimeQuotaRestore
open Finset Model ExecutableRestoreV8
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {D F : Finset E} {C : Finset V}
    {U : Finset (Finset V)} {c : E → ℚ}
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

theorem repairBlock_general_spec
    (hacyc : Acyclic g D)
    (lam : ∀ A ∈ U, ∀ B ∈ U, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (hfree : Contraction.FreeInterior g U (indicator D))
    (hl : ∀ e ∈ D, g.a e ∈ C → g.b e ∈ C → c e = 0)
    (hC : C ∈ U) (x : Finset E) (hp : Contraction.n g x C % 2 = 0)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) :
    let y := repairBlock g D C vs es x
    (∀ e, ¬ (g.a e ∈ C ∧ g.b e ∈ C) → (e ∈ y ↔ e ∈ x)) ∧
    (∀ e ∈ y, g.a e ∈ C → g.b e ∈ C → c e = 0) ∧
    (∀ v ∈ C, Contraction.n g y {v} % 2 = 0) ∧
    (∀ A ∈ U, A ⊆ C → Contraction.n g y A ≤ Contraction.n g x C) := by
  obtain ⟨y,hag,hcost,hpar,hcap⟩ :=
    Contraction.general_lift_of_free lam hfree C hC x hp
  have ha (e : E) (h : e ∉ ExecutableRestoreV8.interior g C) : e ∈ y ↔ e ∈ x :=
    hag e (by simpa [ExecutableRestoreV8.interior] using h)
  have hc : ∀ e ∈ y, e ∈ ExecutableRestoreV8.interior g C → e ∈ D := by
    intro e hy hi
    have hh : g.a e ∈ C ∧ g.b e ∈ C := by simpa [ExecutableRestoreV8.interior] using hi
    have h := hcost e hy hh.1 hh.2
    by_contra hn
    simp [indicator,hn] at h
  rw [repair_eq hacyc vs es hv he ha hc hpar]
  exact ⟨hag,fun e hy ha hb => hl e (hc e hy (by simp [ExecutableRestoreV8.interior,ha,hb])) ha hb,hpar,hcap⟩

omit [Fintype V] in
private theorem eq_outside {x y : Finset E}
    (hag : ∀ e, ¬ (g.a e ∈ C ∧ g.b e ∈ C) → (e ∈ y ↔ e ∈ x))
    {A : Finset V} (ha : C ⊆ A ∨ Disjoint C A) :
    Contraction.n g y A = Contraction.n g x A := by
  unfold Contraction.n
  congr 1
  ext e
  rw [mem_inter, mem_inter]
  by_cases h : e ∈ g.cut A
  · have hout : ¬ (g.a e ∈ C ∧ g.b e ∈ C) := by
      rintro ⟨hl,hr⟩
      rcases ha with ha | ha
      · rcases Contraction.mem_cut.mp h with hh|hh
        · exact hh.2 (ha hr)
        · exact hh.2 (ha hl)
      · rcases Contraction.mem_cut.mp h with hh|hh
        · exact disjoint_left.mp ha hl hh.1
        · exact disjoint_left.mp ha hr hh.1
    rw [hag e hout]
  · simp [h]

omit [Fintype V] in
private theorem length_le {x y : Finset E} (hc : ∀ e, 0 ≤ c e)
    (h : ∀ e ∈ y, e ∈ x ∨ c e = 0) : Contraction.len c y ≤ Contraction.len c x := by
  have as_sum (s : Finset E) : Contraction.len c s = ∑ e, if e ∈ s then c e else 0 := by
    unfold Contraction.len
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

theorem scan_general_spec (hacyc : Acyclic g D)
    (lam : ∀ A ∈ U, ∀ B ∈ U, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (hfree : Contraction.FreeInterior g U (indicator D))
    (hc : ∀ e, 0 ≤ c e) {T : Finset V} (ht : ∀ C ∈ U, Disjoint T C)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (hes : ∀ e, e ∈ es)
    (xs : List (Finset V)) (hn : xs.Nodup) (hB : Contraction.Blocks xs.toFinset)
    (hU : xs.toFinset ⊆ U)
    (hl : ∀ C ∈ xs.toFinset, ∀ e ∈ D, g.a e ∈ C → g.b e ∈ C → c e = 0)
    (x : Finset E)
    (he : ∀ C ∈ xs.toFinset, Contraction.n g x C % 2 = 0)
    (ho : ∀ v, Contraction.Uncovered xs.toFinset v →
      Contraction.n g x {v} % 2 = (T ∩ {v}).card % 2) :
    let y := scan g D vs es xs x
    Join g T y ∧ Contraction.len c y ≤ Contraction.len c x ∧
      (∀ A, Contraction.Outside xs.toFinset A → Contraction.n g y A = Contraction.n g x A) ∧
      (∀ C ∈ xs.toFinset, ∀ A ∈ U, A ⊆ C → Contraction.n g y A ≤ Contraction.n g x C) := by
  induction xs generalizing x with
  | nil =>
    exact ⟨Contraction.of_singletons (fun v => ho v (by simp [Contraction.Uncovered])),
      le_rfl,fun _ _ => rfl,by simp⟩
  | cons C tail ih =>
    let B := tail.toFinset
    have hCB : C ∉ B := by simpa [B] using (List.nodup_cons.mp hn).1
    have hCb : C ∈ (C::tail).toFinset := by simp
    have hsub : B ⊆ (C::tail).toFinset := by simp [B]
    have hdis (A : Finset V) (ha : A ∈ B) : Disjoint C A :=
      hB C hCb A (hsub ha) (fun h => hCB (h ▸ ha))
    let z := repairBlock g D C vs es x
    obtain ⟨hez,hcost,hpar,hsmall⟩ := repairBlock_general_spec hacyc lam hfree
      (hl C hCb) (hU hCb) x (he C hCb) vs es hv hes
    have hlen : Contraction.len c z ≤ Contraction.len c x := by
      apply length_le hc
      intro e hh
      by_cases h : g.a e ∈ C ∧ g.b e ∈ C
      · exact Or.inr (hcost e hh h.1 h.2)
      · exact Or.inl ((hez e h).mp hh)
    have hkeep (A : Finset V) (ha : A ∈ B) : Contraction.n g z A = Contraction.n g x A :=
      eq_outside hez (Or.inr (hdis A ha))
    have hz (v : V) (hvb : Contraction.Uncovered B v) :
        Contraction.n g z {v} % 2 = (T ∩ {v}).card % 2 := by
      by_cases hvC : v ∈ C
      · have hvT := disjoint_right.mp (ht C (hU hCb)) hvC
        rw [hpar v hvC,disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hvT)]
        rfl
      · rw [eq_outside hez (Or.inr (disjoint_singleton_right.mpr hvC))]
        apply ho
        intro A ha
        rcases mem_insert.mp (show A ∈ insert C B by simpa [B] using ha) with h|h
        · exact h.symm ▸ hvC
        · exact hvb A h
    obtain ⟨hj,hl',hf,hs⟩ := ih (List.nodup_cons.mp hn).2
      (fun A ha C hc => hB A (hsub ha) C (hsub hc))
      (hsub.trans hU) (fun A ha => hl A (hsub ha)) z
      (fun A ha => by rw [hkeep A ha]; exact he A (hsub ha)) hz
    refine ⟨hj,hl'.trans hlen,?_,?_⟩
    · intro A ha
      exact (hf A fun B hb => ha B (hsub hb)).trans (eq_outside hez (ha C hCb))
    · intro A ha B' hb hba
      rcases mem_insert.mp (show A ∈ insert C B by simpa [B] using ha) with h|h
      · subst A
        change Contraction.n g (scan g D vs es tail z) B' ≤ Contraction.n g x C
        rw [hf B' (fun A ha => Or.inr ((hdis A ha).symm.mono_right hba))]
        exact hsmall B' hb hba
      · rw [← hkeep A h]; exact hs A h B' hb hba

theorem restore_general_spec (hacyc : Acyclic g D)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (hes : ∀ e, e ∈ es)
    (regions : List (Finset V)) (hn : regions.Nodup)
    {B A : Finset (Finset V)} {Y : Finset V} {Q : Finset E}
    (hr : ∀ C ∈ B, C ∈ regions) (hB : Contraction.Blocks B) (hsub : B ⊆ A)
    (ht : ∀ C ∈ A, Disjoint Y C) (hc : ∀ e, 0 ≤ c e)
    (lam : ∀ C ∈ A, ∀ C' ∈ A, C ⊆ C' ∨ C' ⊆ C ∨ Disjoint C C')
    (hfree : Contraction.FreeInterior g A (indicator D))
    (hl : ∀ C ∈ B, ∀ e ∈ D, g.a e ∈ C → g.b e ∈ C → c e = 0)
    (hj : Join (TwinStep.contract g B) (TwinStep.tags Y) Q)
    (q : Finset V → ℕ)
    (bound : ∀ C ∈ B, (Q ∩ (TwinStep.contract g B).cut {C}).card ≤ q C)
    (mono : ∀ C ∈ B, ∀ A' ∈ A, A' ⊆ C → q C ≤ q A') :
    let G := restorePick g D vs es regions B A Y c Q
    Join g Y G ∧ cost c (ind G) ≤ cost c (ind Q) ∧
      ∀ C ∈ B, ∀ A' ∈ A, A' ⊆ C → mass (ind G) (g.cut A') ≤ q A' := by
  have htB := fun C hC => ht C (hsub hC)
  have parity (S : Finset (Finset V)) :
      Contraction.n g Q (TwinStep.pull B S) % 2 = (Y ∩ TwinStep.pull B S).card % 2 := by
    have hh := hj S
    rwa [TwinStep.pull_cut,TwinStep.pull_count htB] at hh
  have he : ∀ C ∈ B, Contraction.n g Q C % 2 = 0 := by
    intro C hC
    have hh := parity {C}
    rwa [TwinStep.pull_block hB hC,disjoint_iff_inter_eq_empty.mp (htB C hC),card_empty] at hh
  have ho : ∀ v, Contraction.Uncovered B v →
      Contraction.n g Q {v} % 2 = (Y ∩ {v}).card % 2 := by
    intro v hv
    have hh := parity {{v}}
    rwa [TwinStep.pull_fixed hv] at hh
  let xs := regions.filter (· ∈ B)
  have hx : xs.toFinset = B := by
    ext C
    simp only [xs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨hr C h,h⟩⟩
  have hxs : xs.Nodup := hn.filter _
  obtain ⟨hjoin,hcost,_,hcap⟩ := scan_general_spec hacyc lam hfree hc ht vs es hv hes
    xs hxs (by rw [hx]; exact hB) (by rwa [hx]) (by rwa [hx]) Q (by rwa [hx])
    (by rwa [hx])
  refine ⟨hjoin,?_,?_⟩
  · rw [cost_ind,cost_ind]
    exact hcost
  · intro C hC A' hA hCA
    have hq := bound C hC
    rw [TwinStep.pull_cut,TwinStep.pull_block hB hC] at hq
    have hh := hcap C (by rwa [hx]) A' hA hCA
    rw [mass_ind]
    exact_mod_cast hh.trans (hq.trans (mono C hC A' hA hCA))


#print axioms restore_general_spec
end PCTSP.RuntimeQuotaRestore
