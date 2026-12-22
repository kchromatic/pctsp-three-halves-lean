module

public import PCTSP.CutParity

@[expose] public section

/-!
# Single-region lifting via parity and uncrossing

No choice of spanning trees or paths is required. First realize even
degrees with a prescribed set of mutable edge labels. To control a proper
subregion D of C, delete as many D-boundary edges internal to C as possible,
retaining even degrees in C \ D. A cut witness for each indispensable edge
allows C to be shrunk without increasing its boundary. Hence D now has no
more boundary edges than C did. Restore parity freely in D. By treating
larger regions first, these repairs never increase an earlier boundary.
-/

namespace PCTSP.Contraction
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Every nontrivial cut of a region has a zero-length edge within it. -/
def FreeInterior (g : Graph V E) (U : Finset (Finset V)) (c : E → ℚ) : Prop :=
  ∀ C ∈ U, ∀ S ⊂ C, S.Nonempty →
    ∃ e ∈ g.cut S, g.a e ∈ C ∧ g.b e ∈ C ∧ c e = 0

variable {g : Graph V E} {C D S : Finset V} {x y B : Finset E}
  {U : Finset (Finset V)} {c : E → ℚ}

private def EvenAt (g : Graph V E) (x : Finset E) (C : Finset V) : Prop :=
  ∀ v ∈ C, n g x {v} % 2 = 0

private theorem even_boundary (h : EvenAt g x S) : n g x S % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp [n, Graph.cut]
  | @insert v S hv ih =>
    rw [n_insert g x hv]
    have h' := ih (fun w hw => h w (mem_insert_of_mem hw))
    have h'' := h v (mem_insert_self _ _)
    omega

private theorem even_complement (h : EvenAt g x (C \ D)) :
    n g x C % 2 = n g x (C ∩ D) % 2 := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert v C hv ih =>
    have h' := ih (fun w hw => h w (mem_sdiff.mpr
      ⟨mem_insert_of_mem (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩))
    rw [n_insert g x hv]
    by_cases hd : v ∈ D
    · have he : insert v C ∩ D = insert v (C ∩ D) := by
        ext u
        by_cases hu : u = v <;> simp [hu, hd]
      rw [he, n_insert g x (show v ∉ C ∩ D by simp [hv])]
      omega
    · have he : insert v C ∩ D = C ∩ D := by
        ext u
        by_cases hu : u = v <;> simp [hu, hd]
      rw [he]
      have hv' := h v (mem_sdiff.mpr ⟨mem_insert_self _ _, hd⟩)
      omega

private def Agree (x y B : Finset E) : Prop := ∀ e, e ∉ B → (e ∈ y ↔ e ∈ x)

private theorem eq_boundary (h : Agree x y B) (hd : Disjoint B (g.cut S)) :
    n g y S = n g x S := by
  unfold n
  congr 1
  ext e
  by_cases he : e ∈ g.cut S
  · simp [he, h e (disjoint_left.mp hd.symm he)]
  · simp [he]

private theorem toggle (g : Graph V E) (y : Finset E) (e : E) :
    ∃ z, (∀ d, d ≠ e → (d ∈ z ↔ d ∈ y)) ∧
      ∀ S, n g z S % 2 = (n g y S + (if e ∈ g.cut S then 1 else 0)) % 2 := by
  have add (t : Finset E) (he : e ∉ t) (S : Finset V) :
      n g (insert e t) S = n g t S + (if e ∈ g.cut S then 1 else 0) := by
    unfold n
    by_cases h : e ∈ g.cut S
    · have hh : insert e t ∩ g.cut S = insert e (t ∩ g.cut S) := by
        ext d
        by_cases hd : d = e <;> simp [hd, h]
      rw [hh, card_insert_of_notMem (by simp [he]), ite_eq_left h]
    · have hh : insert e t ∩ g.cut S = t ∩ g.cut S := by
        ext d
        by_cases hd : d = e <;> simp [hd, h]
      rw [hh, ite_eq_right h, add_zero]
  by_cases h : e ∈ y
  · refine ⟨y.erase e, fun d hd => by simp [hd], ?_⟩
    intro S
    have hh := add (y.erase e) (notMem_erase e y) S
    rw [insert_erase h] at hh
    split_ifs at * <;> omega
  · exact ⟨insert e y, fun d hd => by simp [hd], fun S => by rw [add y h S]⟩

/-- A parity completion fails only at a cut disjoint from all mutable edges.
For the proof, move the one possible remaining odd vertex across mutable edges. -/
private theorem fill (g : Graph V E) (x B : Finset E) (C : Finset V)
    (h : ∀ S ⊆ C, Disjoint B (g.cut S) → n g x S % 2 = 0) :
    ∃ y, Agree x y B ∧ EvenAt g y C := by
  induction C using Finset.induction_on with
  | empty => exact ⟨x, fun _ _ => Iff.rfl, by simp [EvenAt]⟩
  | @insert v A hv ih =>
    obtain ⟨y, hay, hy⟩ := ih (fun S hs => h S (hs.trans (subset_insert _ _)))
    by_contra hn
    have hyv : n g y {v} % 2 ≠ 0 := by
      intro he
      refine hn ⟨y, hay, ?_⟩
      intro w hw
      rcases mem_insert.mp hw with hh | hh
      · exact hh.symm ▸ he
      exact hy w hh
    let P := fun u => ∃ z, Agree x z B ∧ ∀ w ∈ insert v A, w ≠ u → n g z {w} % 2 = 0
    classical
    let S := (insert v A).filter P
    have vs : v ∈ S := mem_filter.mpr ⟨mem_insert_self _ _,
      y, hay, fun w hw he => hy w ((mem_insert.mp hw).resolve_left he)⟩
    have hd : Disjoint B (g.cut S) := by
      refine disjoint_left.mpr ?_
      intro e he hes
      obtain ⟨u, d, hu, hd, hord⟩ : ∃ u d, u ∈ S ∧ d ∉ S ∧
          ((g.a e = u ∧ g.b e = d) ∨ (g.a e = d ∧ g.b e = u)) := by
        rcases mem_cut.mp hes with hh | hh
        · exact ⟨_, _, hh.1, hh.2, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, _, hh.1, hh.2, Or.inr ⟨rfl, rfl⟩⟩
      have hud : u ≠ d := fun h' => hd (h' ▸ hu)
      obtain ⟨z, haz, hz⟩ := (mem_filter.mp hu).2
      have hzu : n g z {u} % 2 ≠ 0 := by
        intro h'
        refine hn ⟨z, haz, ?_⟩
        intro w hw
        by_cases he' : w = u
        · rw [he']; exact h'
        exact hz w hw he'
      obtain ⟨z', hz', hn'⟩ := toggle g z e
      have haz' : Agree x z' B := fun f hf =>
        (hz' f (fun he' => hf (he'.symm ▸ he))).trans (haz f hf)
      have good : ∀ w ∈ insert v A, w ≠ d → n g z' {w} % 2 = 0 := by
        intro w hw hwd
        rw [hn']
        by_cases hwu : w = u
        · subst w
          have hcu : e ∈ g.cut {u} := by
            rcases hord with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [mem_cut, ha, hb, hud.symm]
          rw [ite_eq_left hcu]
          omega
        have hcw : e ∉ g.cut {w} := by
          rcases hord with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [mem_cut, ha, hb, Ne.symm hwu, hwd.symm]
        rw [ite_eq_right hcw, add_zero]
        exact hz w hw hwu
      by_cases hda : d ∈ insert v A
      · exact hd (mem_filter.mpr ⟨hda, z', haz', good⟩)
      exact hn ⟨z', haz', fun w hw => good w hw (fun e' => hda (e' ▸ hw))⟩
    have h0 := h S (filter_subset _ _) hd
    rw [← eq_boundary hay hd, ← insert_erase vs, n_insert _ _ (notMem_erase v S)] at h0
    have h1 : EvenAt g y (S.erase v) := by
      intro u hu
      obtain ⟨hne, hu'⟩ := mem_erase.mp hu
      exact hy u ((mem_insert.mp (mem_filter.mp hu').1).resolve_left hne)
    have h2 := even_boundary h1
    omega


private def inner (g : Graph V E) (C : Finset V) : Finset E :=
  univ.filter (fun e => g.a e ∈ C ∧ g.b e ∈ C)

omit [DecidableEq E] in
private theorem in_inner {e : E} : e ∈ inner g C ↔ g.a e ∈ C ∧ g.b e ∈ C := by
  simp [inner]

omit [DecidableEq E] in
private theorem inner_mono (g : Graph V E) (h : D ⊆ C) : inner g D ⊆ inner g C := by
  intro e he
  obtain ⟨ha,hb⟩ := in_inner.mp he
  exact in_inner.mpr ⟨h ha, h hb⟩

omit [DecidableEq E] in
private theorem misses (g : Graph V E) (h : D ⊆ C ∨ Disjoint D C) :
    Disjoint (inner g D) (g.cut C) := by
  refine disjoint_left.mpr ?_
  intro e he h'
  obtain ⟨ha,hb⟩ := in_inner.mp he
  rcases h with h | h <;> rcases mem_cut.mp h' with hh | hh
  · exact hh.2 (h hb)
  · exact hh.2 (h ha)
  · exact disjoint_left.mp h ha hh.1
  · exact disjoint_left.mp h hb hh.1

private theorem same (h : Agree x y (inner g D)) (hd : D ⊆ C ∨ Disjoint D C) :
    n g y C = n g x C :=
  eq_boundary h (misses g hd)

/-- Remove all interior edges; the free ones suffice for parity. -/
private theorem free_fill (hf : FreeInterior g U c) (hc : C ∈ U) (hp : n g x C % 2 = 0) :
    ∃ y, Agree x y (inner g C) ∧ (∀ e ∈ y, e ∈ inner g C → c e = 0) ∧ EvenAt g y C := by
  let z := x \ inner g C
  have haz : Agree x z (inner g C) := fun e he => by simp [z,he]
  let B := (inner g C).filter (fun e => c e = 0)
  have h : ∀ S ⊆ C, Disjoint B (g.cut S) → n g z S % 2 = 0 := by
    intro S hs hd
    by_cases h0 : S.Nonempty
    · by_cases he : C ⊆ S
      · rw [Subset.antisymm hs he, same haz (Or.inl (Subset.refl _))]
        exact hp
      obtain ⟨e, he', ha,hb,hh⟩ := hf C hc S ⟨hs, he⟩ h0
      exact False.elim (disjoint_left.mp hd (mem_filter.mpr ⟨in_inner.mpr ⟨ha,hb⟩,hh⟩) he')
    · rw [not_nonempty_iff_eq_empty.mp h0]
      simp [n, Graph.cut]
  obtain ⟨y, hay, hy⟩ := fill g z B C h
  refine ⟨y, ?_, ?_, hy⟩
  · intro e he
    exact (hay e (fun h' => he (mem_filter.mp h').1)).trans (haz e he)
  · intro e he hi
    by_contra hn
    have hz := (hay e (fun h' => hn (mem_filter.mp h').2)).mp he
    exact (mem_sdiff.mp hz).2 hi

/-- Deletion-minimality yields a boundary bound. If a surviving D-boundary
edge e is internal to C, its deletion has a parity witness S ⊆ C \ D.
Removing S from C can expose at most e and hides at least one old edge. -/
private theorem shrink (hd : D ⊆ C) (h_even : EvenAt g y (C \ D))
    (hmin : ∀ z ⊆ y, Agree y z (inner g C) → EvenAt g z (C \ D) →
      n g y D ≤ n g z D) :
    n g y D ≤ n g y C := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hall : y ∩ g.cut D ⊆ y ∩ g.cut C
    · exact card_le_card hall
    obtain ⟨e, he, hec⟩ := Finset.not_subset.mp hall
    have hey := (mem_inter.mp he).1
    have hec' : e ∉ g.cut C := fun h => hec (mem_inter.mpr ⟨hey, h⟩)
    have hei : e ∈ inner g C := by
      apply in_inner.mpr
      rcases mem_cut.mp (mem_inter.mp he).2 with hh | hh
      · exact ⟨hd hh.1, Classical.byContradiction fun hn => hec' (mem_cut.mpr (Or.inl ⟨hd hh.1, hn⟩))⟩
      · exact ⟨Classical.byContradiction fun hn => hec' (mem_cut.mpr (Or.inr ⟨hd hh.1, hn⟩)), hd hh.1⟩
    let B := y.erase e ∩ inner g C
    have hw : ¬ ∀ S ⊆ C \ D, Disjoint B (g.cut S) → n g (y.erase e) S % 2 = 0 := by
      intro hall'
      obtain ⟨z, haz, hz⟩ := fill g (y.erase e) B (C \ D) hall'
      have hzy : z ⊆ y.erase e := by
        intro d hdz
        by_cases hdb : d ∈ B
        · exact (mem_inter.mp hdb).1
        exact (haz d hdb).mp hdz
      have ha : Agree y z (inner g C) := by
        intro d hdi
        rw [haz d (fun h => hdi (mem_inter.mp h).2), mem_erase]
        exact and_iff_right (show d ≠ e from fun h => hdi (h.symm ▸ hei))
      have hsub := hzy.trans (erase_subset _ _)
      have hlt : z ∩ g.cut D ⊂ y ∩ g.cut D := by
        refine ⟨inter_subset_inter_right hsub, fun hn => ?_⟩
        exact notMem_erase e y (hzy (mem_inter.mp (hn he)).1)
      exact (not_lt.mpr (hmin z hsub ha hz)) (card_lt_card hlt)
    push_neg at hw
    obtain ⟨S, hs, hdis, hodd⟩ := hw
    have hsc : S ⊆ C := hs.trans sdiff_subset
    have hd' : D ⊆ C \ S := fun u hu =>
      mem_sdiff.mpr ⟨hd hu, fun h => (mem_sdiff.mp (hs h)).2 hu⟩
    have hne : (y.erase e ∩ g.cut S).Nonempty := by
      by_contra hn
      simp [n, not_nonempty_iff_eq_empty.mp hn] at hodd
    obtain ⟨d,hdx⟩ := hne
    obtain ⟨hdy,hds⟩ := mem_inter.mp hdx
    have hdi : d ∉ inner g C := fun h => disjoint_left.mp hdis (mem_inter.mpr ⟨hdy, h⟩) hds
    have hdc : d ∈ y ∩ g.cut C ∧ d ∉ g.cut (C \ S) := by
      rw [in_inner] at hdi
      refine ⟨mem_inter.mpr ⟨(mem_erase.mp hdy).2, ?_⟩, ?_⟩
      · rcases mem_cut.mp hds with hh | hh
        · exact mem_cut.mpr (Or.inl ⟨hsc hh.1, fun h => hdi ⟨hsc hh.1, h⟩⟩)
        · exact mem_cut.mpr (Or.inr ⟨hsc hh.1, fun h => hdi ⟨h, hsc hh.1⟩⟩)
      · rcases mem_cut.mp hds with hh | hh
        · have hb : g.b d ∉ C := fun h => hdi ⟨hsc hh.1,h⟩
          simp [mem_cut, hh.1, hb]
        · have ha : g.a d ∉ C := fun h => hdi ⟨h,hsc hh.1⟩
          simp [mem_cut, hh.1, ha]
    have hnew : y ∩ g.cut (C \ S) ⊆ insert e ((y ∩ g.cut C).erase d) := by
      intro f hf
      obtain ⟨hfy,hfcs⟩ := mem_inter.mp hf
      by_cases hfe : f = e
      · exact mem_insert.mpr (.inl hfe)
      refine mem_insert_of_mem (mem_erase.mpr ⟨fun h => hdc.2 (h ▸ hfcs),
        mem_inter.mpr ⟨hfy, ?_⟩⟩)
      by_contra hfc
      have hex : f ∈ inner g C ∧ f ∈ g.cut S := by
        rcases mem_cut.mp hfcs with ⟨ha,hb⟩ | ⟨hb,ha⟩
        · obtain ⟨hac,has'⟩ := mem_sdiff.mp ha
          have hbc : g.b f ∈ C := Classical.byContradiction fun hn => hfc (mem_cut.mpr (.inl ⟨hac,hn⟩))
          have hbs : g.b f ∈ S := Classical.byContradiction fun hn => hb (mem_sdiff.mpr ⟨hbc,hn⟩)
          exact ⟨in_inner.mpr ⟨hac,hbc⟩, mem_cut.mpr (.inr ⟨hbs,has'⟩)⟩
        · obtain ⟨hbc,hbs⟩ := mem_sdiff.mp hb
          have hac : g.a f ∈ C := Classical.byContradiction fun hn => hfc (mem_cut.mpr (.inr ⟨hbc,hn⟩))
          have has' : g.a f ∈ S := Classical.byContradiction fun hn => ha (mem_sdiff.mpr ⟨hac,hn⟩)
          exact ⟨in_inner.mpr ⟨hac,hbc⟩, mem_cut.mpr (.inl ⟨has',hbs⟩)⟩
      exact disjoint_left.mp hdis (mem_inter.mpr ⟨mem_erase.mpr ⟨hfe,hfy⟩, hex.1⟩) hex.2
    have hle : n g y (C \ S) ≤ n g y C := by
      refine (card_le_card hnew).trans ((card_insert_le _ _).trans ?_)
      exact (card_erase_add_one hdc.1).le
    have hlt : C \ S ⊂ C := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      have hn : ∀ v ∈ S, False := fun v hv => (mem_sdiff.mp (h (hsc hv))).2 hv
      rcases mem_cut.mp hds with hh | hh
      · exact hn _ hh.1
      · exact hn _ hh.1
    have h_even' : EvenAt g y ((C \ S) \ D) := by
      intro v hv
      exact h_even v (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩)
    refine (ih (C \ S) hlt hd' h_even' ?_).trans hle
    intro z hz ha hpar
    -- The smaller region must also preserve the old parity on S.
    exact hmin z hz (fun f hf => ha f (fun h => hf (inner_mono g (show C \ S ⊆ C from sdiff_subset) h)))
      (by
        intro v hv
        by_cases hvs : v ∈ S
        · have hdv : Disjoint (C \ S) {v} := by simp [hvs]
          rw [same ha (Or.inr hdv)]
          exact h_even v hv
        exact hpar v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hvs⟩, (mem_sdiff.mp hv).2⟩))


private theorem minimize (hd : D ⊆ C) (h : EvenAt g y C) :
    ∃ z ⊆ y, Agree y z (inner g C) ∧ EvenAt g z (C \ D) ∧ n g z D ≤ n g y C := by
  classical
  let L := y.powerset.filter fun z => Agree y z (inner g C) ∧ EvenAt g z (C \ D)
  have hy : y ∈ L := mem_filter.mpr ⟨mem_powerset_self _, fun _ _ => Iff.rfl,
    fun v hv => h v (mem_sdiff.mp hv).1⟩
  obtain ⟨z, hz, hmin⟩ := L.exists_min_image (fun z => n g z D) ⟨y, hy⟩
  obtain ⟨hzy, haz, hpar⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hzy
  refine ⟨z, hsub, haz, hpar, ?_⟩
  rw [← same haz (Or.inl (Subset.refl _))]
  refine shrink hd hpar ?_
  intro w hw ha hp
  exact hmin w (mem_filter.mpr ⟨mem_powerset.mpr (hw.trans hsub),
    fun e he => (ha e he).trans (haz e he), hp⟩)

/-- Repair a single member without increasing any disjoint or enclosing cut. -/
private theorem repair_region (hf : FreeInterior g U c) (hu : D ∈ U) (hd : D ⊆ C)
    (h : EvenAt g y C) (hcost : ∀ e ∈ y, e ∈ inner g C → c e = 0) :
    ∃ w, Agree y w (inner g C) ∧ (∀ e ∈ w, e ∈ inner g C → c e = 0) ∧
      EvenAt g w C ∧ n g w D ≤ n g y C ∧
      ∀ S, D ⊆ S ∨ Disjoint D S → n g w S ≤ n g y S := by
  obtain ⟨z,hzy,haz,hpar,hb⟩ := minimize hd h
  have hd0 : n g z D % 2 = 0 := by
    have hh := even_complement hpar
    rw [inter_eq_right.mpr hd, same haz (Or.inl (Subset.refl _)), even_boundary h] at hh
    exact hh.symm
  obtain ⟨w,haw,hcost',hw⟩ := free_fill hf hu hd0
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact (haw e (fun h' => he (inner_mono g hd h'))).trans (haz e he)
  · intro e he hec
    by_cases hed : e ∈ inner g D
    · exact hcost' e he hed
    exact hcost e (hzy ((haw e hed).mp he)) hec
  · intro v hv
    by_cases hvd : v ∈ D
    · exact hw v hvd
    have hdv : Disjoint D {v} := by simp [hvd]
    rw [same haw (Or.inr hdv)]
    exact hpar v (mem_sdiff.mpr ⟨hv,hvd⟩)
  · rw [same haw (Or.inl (Subset.refl _))]
    exact hb
  · intro S hs
    rw [same haw hs]
    exact card_le_card (inter_subset_inter_right hzy)

/-- Discharge subregion constraints from large to small. -/
private theorem laminar_fill
    (hlam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hf : FreeInterior g U c) (hc : C ∈ U) (hp : n g x C % 2 = 0)
    (W : Finset (Finset V)) (hw : W ⊆ U) (hsub : ∀ A ∈ W, A ⊆ C) :
    ∃ y, Agree x y (inner g C) ∧ (∀ e ∈ y, e ∈ inner g C → c e = 0) ∧
      EvenAt g y C ∧ ∀ A ∈ W, n g y A ≤ n g x C := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases hne : W.Nonempty
    case neg =>
      obtain ⟨y, ha, h0, he⟩ := free_fill hf hc hp
      exact ⟨y, ha, h0, he, by simp [not_nonempty_iff_eq_empty.mp hne]⟩
    obtain ⟨D,hd,hmin⟩ := W.exists_min_image card hne
    obtain ⟨y,hay,h0,he,hb⟩ := ih (W.erase D) (erase_ssubset hd)
      ((erase_subset _ _).trans hw) (fun A hA => hsub A (mem_of_mem_erase hA))
    obtain ⟨w,haw,hcost,hew,hdw,hothers⟩ :=
      repair_region hf (hw hd) (hsub D hd) he h0
    refine ⟨w, fun e h => (haw e h).trans (hay e h), hcost, hew, ?_⟩
    intro A hA
    by_cases had : A = D
    · subst A
      rwa [same hay (Or.inl (Subset.refl _))] at hdw
    refine (hothers A ?_).trans (hb A (mem_erase.mpr ⟨had,hA⟩))
    rcases hlam D (hw hd) A (hw hA) with h | h | h
    · exact Or.inl h
    · exact False.elim (had (eq_of_subset_of_card_le h (hmin A hA)))
    · exact Or.inr h

/-- Single-block lifting is a consequence of laminarity and free interiors.
In fact the proof bounds every descendant cut by the input boundary for
*any* even multiplicity, not only zero and two. -/
theorem lift_of_free (hlam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hfree : FreeInterior g U c) : Lift g U c := by
  intro C hc x hp
  let W := U.filter fun A => A ⊆ C
  obtain ⟨y, hay, hcost, hpar, hb⟩ := laminar_fill hlam hfree hc hp W
    (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2)
  exact ⟨y, fun e h => hay e (mt in_inner.mp h),
    fun e he ha hb' => hcost e he (in_inner.mpr ⟨ha,hb'⟩),
    hpar, fun h A ha hs => (hb A (mem_filter.mpr ⟨ha,hs⟩)).trans h⟩

/-- The same laminar fill controls every descendant by the actual
boundary of its enclosing block, without a cap of two. -/
theorem general_lift_of_free
    (hlam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hfree : FreeInterior g U c) : GeneralLift g U c := by
  intro C hc x hp
  let W := U.filter fun A => A ⊆ C
  obtain ⟨y, hay, hcost, hpar, hb⟩ := laminar_fill hlam hfree hc hp W
    (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2)
  exact ⟨y, fun e h => hay e (mt in_inner.mp h),
    fun e he ha hb' => hcost e he (in_inner.mpr ⟨ha,hb'⟩),
    hpar, fun A ha hs => hb A (mem_filter.mpr ⟨ha,hs⟩)⟩

end PCTSP.Contraction

