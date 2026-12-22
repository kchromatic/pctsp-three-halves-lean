module

public import PCTSP.ExecutablePruneV8
public import PCTSP.HistoryForestV6
public import PCTSP.Interiors

@[expose] public section

/-!
Restoration by explicit edgewise parity tests on the merger forest.
For every interior forest edge we remove that edge, compute one of the
two components, and insert the edge iff the fixed exterior has odd
cut parity there. The existing laminar lifting theorem on an artificial
0/1 cost proves that this uniquely determined output has all descendant
caps; it is not invoked as a subroutine of the algorithm.
-/
namespace PCTSP.ExecutableRestoreV8
open Finset Model ExecutableSupplementV7 ExecutablePruneV8
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {D F : Finset E} {C : Finset V}

def Acyclic (g : Graph V E) (D : Finset E) : Prop :=
  ∀ H ⊆ D, (∀ S : Finset V, Even (H ∩ g.cut S).card) → H = ∅

omit [Fintype V] in
theorem acyclic_mono (h : Acyclic g D) (hsub : F ⊆ D) : Acyclic g F :=
  fun H hs he => h H (hs.trans hsub) he

omit [Fintype V] in
/-- Global merger forest is acyclic, by disjointness of current components
and the already-certified acyclicity of every individual history. -/
theorem history_acyclic {R : Finset V} (f : Growth.Forest g R) : Acyclic g f.D := by
  intro H hH hpar
  refine eq_empty_of_forall_notMem ?_
  intro e he
  obtain ⟨A,hA,hAe⟩ := mem_biUnion.mp (hH he)
  have heq (S : Finset V) : (H ∩ f.Dof A) ∩ g.cut S = H ∩ g.cut (S ∩ A) := by
    ext d
    by_cases hd : d ∈ H
    · obtain ⟨B,hB,hBd⟩ := mem_biUnion.mp (hH hd)
      by_cases hBA : B = A
      · subst B
        obtain ⟨ha,hb⟩ := (f.hist A hA).ends d hBd
        simp [hd,hBd,Graph.cut,ha,hb]
      · have hdis := f.disjoint hB hA hBA
        obtain ⟨ha,hb⟩ := (f.hist B hB).ends d hBd
        have hna : g.a d ∉ A := fun h => disjoint_left.mp hdis ha h
        have hnb : g.b d ∉ A := fun h => disjoint_left.mp hdis hb h
        have hn : d ∉ f.Dof A := fun h => hna ((f.hist A hA).ends d h).1
        simp [hd,hn,hna,hnb,Graph.cut]
    · simp [hd]
  have hnil := (f.hist A hA).acyclic (H ∩ f.Dof A) inter_subset_right
    (fun S => by rw [heq]; exact hpar _)
  have hh : e ∈ H ∩ f.Dof A := mem_inter.mpr ⟨he,hAe⟩
  rw [hnil] at hh
  exact notMem_empty _ hh

def interior (g : Graph V E) (C : Finset V) : Finset E :=
  univ.filter (fun e => g.a e ∈ C ∧ g.b e ∈ C)

def interiorForest (g : Graph V E) (D : Finset E) (C : Finset V) : Finset E :=
  D ∩ interior g C

def exterior (g : Graph V E) (C : Finset V) (x : Finset E) : Finset E :=
  x \ interior g C

/-- Side of an edge, computed by materializing routes to its second
endpoint after removal of that edge. -/
def side (g : Graph V E) (F : Finset E) (e : E)
    (vs : List V) (es : List E) : Finset V :=
  seen g (F.erase e) {g.b e} vs es (Fintype.card V)

omit [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] in
private theorem path_inside {u v : V} {p : List E}
    (hends : ∀ e ∈ F, g.a e ∈ C ∧ g.b e ∈ C)
    (hp : Path g F u v p) (hv : v ∈ C) : u ∈ C := by
  cases hp with
  | refl => exact hv
  | step he edge _ =>
    rcases edge with h|h
    · exact h.1 ▸ (hends _ he).1
    · exact h.2 ▸ (hends _ he).2

/-- Acyclicity implies that every retained forest edge is the only
forest edge crossing its computed side. -/
theorem side_spec (hacyc : Acyclic g F)
    (hens : ∀ e ∈ F, g.a e ∈ C ∧ g.b e ∈ C)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    {e : E} (hef : e ∈ F) :
    let S := side g F e vs es
    S ⊆ C ∧ F ∩ g.cut S = {e} := by
  have hn : route g (F.erase e) (g.a e) (g.b e) vs es = none := by
    cases hr : route g (F.erase e) (g.a e) (g.b e) vs es with
    | none => rfl
    | some rp =>
      obtain ⟨w,p⟩ := rp
      obtain ⟨_,hpath⟩ := route_sound hr
      obtain ⟨hs,hp⟩ := togglePath_full hpath (empty_subset (F.erase e))
      let J := insert e (togglePath ∅ p)
      have hsub : J ⊆ F := insert_subset hef (hs.trans (erase_subset _ _))
      have hno : e ∉ togglePath ∅ p := fun h => notMem_erase e F (hs h)
      have hpar (S : Finset V) : Even (J ∩ g.cut S).card := by
        have hcut : ((g.a e ∈ S ∧ g.b e ∉ S) ∨ (g.b e ∈ S ∧ g.a e ∉ S)) ↔ e ∈ g.cut S :=
          Contraction.mem_cut.symm
        have h := hp S
        rw [show (if (g.a e ∈ S ∧ g.b e ∉ S) ∨ (g.b e ∈ S ∧ g.a e ∉ S) then 1 else 0) =
          (if e ∈ g.cut S then 1 else 0 : ℕ) by simp [hcut]] at h
        simp only [empty_inter,card_empty,zero_add] at h
        rw [Nat.even_iff]
        by_cases hc : e ∈ g.cut S
        · have hh : J ∩ g.cut S = insert e (togglePath ∅ p ∩ g.cut S) := by
            ext d
            by_cases hd : d = e <;> simp [J,hd,hc]
          rw [hh,card_insert_of_notMem (by simp [hno])]
          rw [if_pos hc] at h
          omega
        · have hh : J ∩ g.cut S = togglePath ∅ p ∩ g.cut S := by
            ext d
            by_cases hd : d = e <;> simp [J,hd,hc]
          rw [hh,if_neg hc] at *
          omega
      have hnil := hacyc J hsub hpar
      have hj : e ∈ J := mem_insert_self _ _
      rw [hnil] at hj
      exact (notMem_empty _ hj).elim
  obtain ⟨hb,ha,hS⟩ := route_none_seen hv (fun f _ => he f) hn
  let S := side g F e vs es
  change g.b e ∈ S at hb
  change g.a e ∉ S at ha
  change F.erase e ∩ g.cut S = ∅ at hS
  refine ⟨?_,?_⟩
  · intro u hu
    have hh := (mem_seen g (F.erase e) {g.b e} vs es (Fintype.card V) u).mp hu
    change (route g (F.erase e) u (g.b e) vs es).isSome at hh
    cases hr : route g (F.erase e) u (g.b e) vs es with
    | none => simp [hr] at hh
    | some rp =>
      obtain ⟨v,p⟩ := rp
      obtain ⟨_,hp⟩ := route_sound hr
      exact path_inside (fun d hd => hens d (mem_of_mem_erase hd)) hp (hens e hef).2
  · ext d
    constructor
    · intro hd
      by_contra hn
      have hne : d ≠ e := fun h => hn (mem_singleton.mpr h)
      have hh := mem_inter.mpr ⟨mem_erase.mpr ⟨hne,(mem_inter.mp hd).1⟩,(mem_inter.mp hd).2⟩
      rw [hS] at hh
      exact notMem_empty _ hh
    · intro hd
      rw [mem_singleton.mp hd]
      exact mem_inter.mpr ⟨hef,Contraction.mem_cut.mpr (.inr ⟨hb,ha⟩)⟩

/-- Actual block repair. No minimization or join search is performed. -/
def repairBlock (g : Graph V E) (D : Finset E) (C : Finset V)
    (vs : List V) (es : List E) (x : Finset E) : Finset E :=
  let F := interiorForest g D C
  let O := exterior g C x
  O ∪ F.filter (fun e => (O ∩ g.cut (side g F e vs es)).card % 2 = 1)

omit [Fintype V] in
/-- Even singleton degrees throughout C imply even cut count for every
subregion of C. -/
private theorem even_sub {y : Finset E} (h : ∀ v ∈ C, Contraction.n g y {v} % 2 = 0)
    (S : Finset V) (hs : S ⊆ C) : Contraction.n g y S % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp [Contraction.n,Graph.cut]
  | @insert v S hv ih =>
    rw [Contraction.n_insert g y hv]
    have h1 := h v (hs (mem_insert_self _ _))
    have h2 := ih (fun a ha => hs (mem_insert_of_mem ha))
    omega

/-- The actual repair equals *every* parity repair supported by the
interior forest and agreeing outside C. Singleton-cut witnesses directly
determine each interior edge. -/
theorem repair_eq (hacyc : Acyclic g D)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    {x y : Finset E}
    (hag : ∀ e, e ∉ interior g C → (e ∈ y ↔ e ∈ x))
    (hF : ∀ e ∈ y, e ∈ interior g C → e ∈ D)
    (hpar : ∀ v ∈ C, Contraction.n g y {v} % 2 = 0) :
    repairBlock g D C vs es x = y := by
  let F := interiorForest g D C
  let O := exterior g C x
  have hO : ∀ e, e ∈ O ↔ e ∈ y ∧ e ∉ interior g C := by
    intro e
    by_cases hi : e ∈ interior g C
    · simp [O,exterior,hi]
    · simp [O,exterior,hi,hag e hi]
  have hens : ∀ e ∈ F, g.a e ∈ C ∧ g.b e ∈ C := by
    intro e he
    simpa [interior] using (mem_inter.mp he).2
  have ac : Acyclic g F := acyclic_mono hacyc inter_subset_left
  ext e
  change e ∈ O ∪ F.filter (fun e => (O ∩ g.cut (side g F e vs es)).card % 2 = 1) ↔ e ∈ y
  by_cases hi : e ∈ interior g C
  · have hno : e ∉ O := fun h => (hO e).mp h |>.2 hi
    by_cases hd : e ∈ D
    · have hef : e ∈ F := mem_inter.mpr ⟨hd,hi⟩
      let S := side g F e vs es
      obtain ⟨hSC,hS⟩ := side_spec ac hens vs es hv he hef
      change S ⊆ C at hSC
      change F ∩ g.cut S = {e} at hS
      have hy : (y ∩ g.cut S).card % 2 = 0 := even_sub hpar S hSC
      have hycut : y ∩ g.cut S = (O ∩ g.cut S) ∪ (if e ∈ y then {e} else ∅) := by
        ext f
        by_cases hf : f ∈ interior g C
        · have hn : f ∉ O := fun h => (hO f).mp h |>.2 hf
          constructor
          · intro hh
            obtain ⟨hfy,hfc⟩ := mem_inter.mp hh
            have hh' : f ∈ F ∩ g.cut S :=
              mem_inter.mpr ⟨mem_inter.mpr ⟨hF f hfy hf,hf⟩,hfc⟩
            rw [hS] at hh'
            have hfe := mem_singleton.mp hh'
            subst f
            simp [hfy]
          · intro hh
            have hh' := (mem_union.mp hh).resolve_left (fun h => hn (mem_inter.mp h).1)
            split at hh'
            next hy =>
              have hfe := mem_singleton.mp hh'
              subst f
              have hc : e ∈ F ∩ g.cut S := by rw [hS]; simp
              exact mem_inter.mpr ⟨hy,(mem_inter.mp hc).2⟩
            next => simp at hh'
        · have hne : f ≠ e := fun h => hf (h ▸ hi)
          by_cases ey : e ∈ y <;> simp [hO f,hf,hne,ey]
      have hparity : (O ∩ g.cut S).card % 2 = 1 ↔ e ∈ y := by
        rw [hycut] at hy
        by_cases ey : e ∈ y
        · have hdis : Disjoint (O ∩ g.cut S) ({e} : Finset E) :=
            disjoint_singleton_right.mpr (fun h => hno (mem_inter.mp h).1)
          rw [if_pos ey,card_union_of_disjoint hdis,card_singleton] at hy
          simp [ey]
          omega
        · simp [ey] at hy ⊢
          omega
      simpa only [mem_union,mem_filter,hno,false_or,hef,true_and] using hparity
    · have hne : e ∉ F := fun h => hd (mem_inter.mp h).1
      have hy : e ∉ y := fun h => hd (hF e h hi)
      simp [hno,hne,hy]
  · have hnf : e ∉ F := fun h => hi (mem_inter.mp h).2
    simp [hnf,hO e,hi]

end PCTSP.ExecutableRestoreV8

namespace PCTSP.ExecutableRestoreV8
open Finset Model
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {D : Finset E} {C : Finset V} {U : Finset (Finset V)}
    {c : E → ℚ}

def indicator (D : Finset E) (e : E) : ℚ := if e ∈ D then 0 else 1

/-- The prior existential lift supplies a characterization of the actual
repair, not a call to a noncomputable algorithm. -/
theorem repairBlock_spec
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
    (Contraction.n g x C ≤ 2 → ∀ A ∈ U, A ⊆ C → Contraction.n g y A ≤ 2) := by
  obtain ⟨y,hag,hcost,hpar,hcap⟩ :=
    Contraction.lift_of_free lam hfree C hC x hp
  have ha (e : E) (h : e ∉ interior g C) : e ∈ y ↔ e ∈ x :=
    hag e (by simpa [interior] using h)
  have hc : ∀ e ∈ y, e ∈ interior g C → e ∈ D := by
    intro e hy hi
    have hh : g.a e ∈ C ∧ g.b e ∈ C := by simpa [interior] using hi
    have h := hcost e hy hh.1 hh.2
    by_contra hn
    simp [indicator,hn] at h
  rw [repair_eq hacyc vs es hv he ha hc hpar]
  exact ⟨hag,fun e hy ha hb => hl e (hc e hy (by simp [interior,ha,hb])) ha hb,hpar,hcap⟩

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

/-- Sequentially repair the disjoint maximal light blocks. The order is
an explicit sublist of the growth-region enumeration. -/
def scan (g : Graph V E) (D : Finset E) (vs : List V) (es : List E) :
    List (Finset V) → Finset E → Finset E
  | [], x => x
  | C::tail, x => scan g D vs es tail (repairBlock g D C vs es x)

theorem scan_spec (hacyc : Acyclic g D)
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
      (∀ C ∈ xs.toFinset, Contraction.n g x C ≤ 2 → ∀ A ∈ U, A ⊆ C → Contraction.n g y A ≤ 2) := by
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
    obtain ⟨hez,hcost,hpar,hsmall⟩ := repairBlock_spec hacyc lam hfree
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
    · intro A ha hle B' hb hba
      rcases mem_insert.mp (show A ∈ insert C B by simpa [B] using ha) with h|h
      · subst A
        change Contraction.n g (scan g D vs es tail z) B' ≤ 2
        rw [hf B' (fun A ha => Or.inr ((hdis A ha).symm.mono_right hba))]
        exact hsmall hle B' hb hba
      · exact hs A h (by rw [hkeep A h]; exact hle) B' hb hba

/-- Only maximal blocks are scanned; the parameter A (all descendants)
and tariffs are used in certification, rather than in evaluation. -/
def restorePick (g : Graph V E) (D : Finset E) (vs : List V) (es : List E)
    (regions : List (Finset V)) (B _A : Finset (Finset V)) (_T : Finset V)
    (_c : E → ℚ) (Q : Finset E) : Finset E :=
  scan g D vs es (regions.filter (· ∈ B)) Q

/-- Actual restoration contract on a supplied compatible acyclic forest.
The caller supplies only the explicit growth-region enumeration; no
mathematical witness selection occurs in evaluation. -/
theorem restore_spec (hacyc : Acyclic g D)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (hes : ∀ e, e ∈ es)
    (regions : List (Finset V)) (hn : regions.Nodup)
    {B A : Finset (Finset V)} {Y : Finset V} {Q : Finset E}
    (hr : ∀ C ∈ B, C ∈ regions) (hB : Contraction.Blocks B) (hsub : B ⊆ A)
    (ht : ∀ C ∈ A, Disjoint Y C) (hc : ∀ e, 0 ≤ c e)
    (lam : ∀ C ∈ A, ∀ C' ∈ A, C ⊆ C' ∨ C' ⊆ C ∨ Disjoint C C')
    (hfree : Contraction.FreeInterior g A (indicator D))
    (hl : ∀ C ∈ B, ∀ e ∈ D, g.a e ∈ C → g.b e ∈ C → c e = 0)
    (hj : Join (TwinStep.contract g B) (TwinStep.tags Y) Q)
    (bound : ∀ C ∈ B, (Q ∩ (TwinStep.contract g B).cut {C}).card ≤ 2) :
    let G := restorePick g D vs es regions B A Y c Q
    Join g Y G ∧ cost c (ind G) ≤ cost c (ind Q) ∧
      ∀ C ∈ B, ∀ A' ∈ A, A' ⊆ C → mass (ind G) (g.cut A') ≤ 2 := by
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
  obtain ⟨hjoin,hcost,_,hcap⟩ := scan_spec hacyc lam hfree hc ht vs es hv hes
    xs hxs (by rw [hx]; exact hB) (by rwa [hx]) (by rwa [hx]) Q (by rwa [hx])
    (by rwa [hx])
  refine ⟨hjoin,?_,?_⟩
  · rw [cost_ind,cost_ind]
    exact hcost
  · intro C hC A' hA hCA
    have hq := bound C hC
    rw [TwinStep.pull_cut,TwinStep.pull_block hB hC] at hq
    have hh := hcap C (by rwa [hx]) hq A' hA hCA
    rw [mass_ind]
    exact_mod_cast hh

end PCTSP.ExecutableRestoreV8

namespace PCTSP.ExecutableRestoreV8
open Finset Model Interpolation TwinStep DiscountedV6
open Contraction (FreeInterior Blocks)
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {T R : Finset V} {U : Finset (Finset V)}
    {l : E → ℚ} {w : Finset V → ℚ}

/-- Complete direction computation specialized to the actual second-growth
history. The supplied linear domination routine on the compact twin graph
is the only unresolved subroutine in this theorem. Both restoration and
cycle cancellation are now deterministic functions with proved contracts. -/
theorem history_direction_rule
    (f : Growth.Forest g R)
    {linearPick : (B : Finset (Finset V)) → Finset V → (E → ℚ) → (E → ℚ) →
      Finset (↥(CompactTwins.liveEdges (E := E) B))}
    (hpick : CompactTwins.LinearRule g linearPick)
    (hfam : U ⊆ f.fam) (hq : ∀ C ∈ U, Disjoint C R)
    (ht : ∀ C ∈ U, Disjoint T C)
    (hl0 : ∀ e ∈ f.D, l e = 0)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (regions : List (Finset V)) (hreg : regions.Nodup) (hr : ∀ C ∈ U, C ∈ regions) :
    ExecutableLoopV6.DirectionRule g T l U w
      (CompactDirections.pickDirection g T l U w linearPick
        (restorePick g f.D vs es regions) (ExecutablePruneV8.prune g vs es)) := by
  intro z hz
  let L := low g U z
  let B := tops L
  let H := canonicalHeavy g U z
  let b := tariff g l H w
  let Q := CompactTwins.decoded B (linearPick B T z b)
  let G := restorePick g f.D vs es regions B (U \ H) T b Q
  let J := ExecutablePruneV8.prune g vs es G
  change direction g T l U H w z J ∧ Minimal g T J
  have lu : L ⊆ U := filter_subset _ _
  have bl : B ⊆ L := filter_subset _ _
  have bu := bl.trans lu
  have hu : H ⊆ U := filter_subset _ _
  have lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C :=
    fun A hA C hC => f.laminar A (hfam hA) C (hfam hC)
  have hh : ∀ D ∈ H, ∀ A ∈ B, ¬ D ⊆ A :=
    fun D hD A hA h => (mem_filter.mp hD).2 ⟨A,hA,h⟩
  have cover : ∀ C ∈ U \ H, ∃ A ∈ B, C ⊆ A := by
    intro C hc
    obtain ⟨a,n⟩ := mem_sdiff.mp hc
    by_contra hn
    exact n (mem_filter.mpr ⟨a,hn⟩)
  have bu' : B ⊆ U \ H := fun A ha =>
    mem_sdiff.mpr ⟨bu ha,fun h => hh A h A ha (Subset.refl _)⟩
  have hB : Blocks B := tops_disjoint (fun A hA C hC => lam A (lu hA) C (lu hC))
  have bt : ∀ A ∈ B, Disjoint T A := fun A h => ht _ (bu h)
  have hb : ∀ e, 0 ≤ b e := tariff_nonneg hu hl hw
  have hz' : EJ.Feas g T z := ⟨fun e => (hz.1 e).1,hz.2⟩
  have cap : ∀ A ∈ B, mass z (g.cut A) ≤ 2 := fun A ha =>
    (mem_filter.mp (bl ha)).2
  obtain ⟨hjoin,hcheap⟩ := hpick B T z b hB bt hz' cap hb
  obtain ⟨hQ,hcost,hdeg⟩ :=
    CompactTwins.capped_from_compact g B T z b hB bt hz' cap hb hjoin hcheap
  have lam' : ∀ A ∈ U \ H, ∀ C ∈ U \ H, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C :=
    fun A hA C hC => lam A (mem_sdiff.mp hA).1 C (mem_sdiff.mp hC).1
  have hfree : FreeInterior g (U \ H) (indicator f.D) :=
    f.free (sdiff_subset.trans hfam) (fun C hC => hq C (mem_sdiff.mp hC).1)
      (fun e he => if_pos he)
  have hbzero : ∀ C ∈ B, ∀ e ∈ f.D, g.a e ∈ C → g.b e ∈ C → b e = 0 := by
    intro C hC e he h1 h2
    change tariff g l H w e = 0
    rw [tariff,hl0 e he,zero_add]
    apply sum_eq_zero
    intro D hD
    apply if_neg
    intro hcross
    rcases (lam D (hu hD) C (bu hC)).resolve_left (hh D hD C hC) with h|h
    · exact (Contraction.mem_cut.mp hcross).elim (fun k => k.2 (h h2)) (fun k => k.2 (h h1))
    · exact (Contraction.mem_cut.mp hcross).elim (fun k => disjoint_left.mp h k.1 h1)
        (fun k => disjoint_left.mp h k.1 h2)
  obtain ⟨hG,hG',hinside⟩ := restore_spec (history_acyclic f) vs es hv he regions hreg
    (fun C hC => hr C (bu hC)) hB bu' (fun A ha => ht A (mem_sdiff.mp ha).1)
    hb lam' hfree hbzero hQ hdeg
  obtain ⟨hsub,hj,hm⟩ := ExecutablePruneV8.prune_spec g T vs es hv he _ hG
  refine ⟨⟨hj,hu,?_,?_,?_⟩,hm⟩
  · intro C hc
    exact lt_of_not_ge fun h => (mem_filter.mp hc).2 (covered (U := L)
      (mem_filter.mpr ⟨hu hc,h⟩))
  · intro C hc hn
    have hu' := mem_sdiff.mpr ⟨hc,hn⟩
    obtain ⟨A,hA,hCA⟩ := cover C hu'
    apply le_trans _ (hinside A hA C hu' hCA)
    rw [mass_ind,mass_ind]
    exact_mod_cast card_le_card (inter_subset_inter hsub (Subset.refl (g.cut C)))
  · apply le_trans _ (hG'.trans hcost)
    rw [cost_ind,cost_ind]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hb e)

end PCTSP.ExecutableRestoreV8
