module

public import PCTSP.RuntimeZeroForestV10

@[expose] public section

namespace PCTSP.RuntimeZeroForest
open Finset Model RuntimeGraphOps WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open ExecutableRestoreV8 (Acyclic indicator)
open ExecutablePruneV8 (route route_sound route_none_seen togglePath_full)
open ExecutableSupplementV7 (seen mem_seen togglePath)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (regions : List (Finset V)) (l : E → ℚ)
local notation "U" => regions.toFinset

def pack : Input := (netPack g v k,(regions.map (mask v),values k l))

def Candidate (j : ℕ) (e : E) : Prop :=
  l e = 0 ∧ ∃ C ∈ U, C.card = j ∧ g.a e ∈ C ∧ g.b e ∈ C

noncomputable def addTyped (vs : List V) (es : List E) (j : ℕ) (D : Finset E) (e : E) : Finset E := by
  classical
  exact if Candidate g regions l j e ∧ route g D (g.a e) (g.b e) vs es = none then insert e D else D

theorem eligible_pack (j : ℕ) (e : E) :
    eligible (pack g v k regions l,j) (k e).val = true ↔ Candidate g regions l j e := by
  unfold eligible pack Candidate
  dsimp only
  rw [values_get]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_map]
  apply and_congr_right
  intro _
  simp only [exists_exists_and_eq_and]
  simp only [containsEdge,maskCount_mask,internalMask_mask,mask_get,Bool.and_eq_true,decide_eq_true_eq,
    internal,mem_filter,mem_univ,true_and,List.mem_toFinset]

theorem add_pack (vs : List V) (es : List E) (hv : ∀ a, a ∈ vs) (he : ∀ e, e ∈ es)
    (j : ℕ) (D : Finset E) (e : E) :
    add (pack g v k regions l,j) (mask k D) (k e).val = mask k (addTyped g regions l vs es j D e) := by
  classical
  unfold add pack addTyped
  dsimp only
  rw [netPack_record,netPack_n,singletonMask_mask,← RuntimeRestore.reachNet_eq,
    RuntimeRestore.reach_spec g v k _ _ vs es hv (fun f _ => he f),mask_get]
  change (if eligible (pack g v k regions l,j) (k e).val && !decide (g.a e ∈ seen g D {g.b e} vs es (Fintype.card V)) then _ else _) = _
  simp only [mem_seen]
  change (if eligible (pack g v k regions l,j) (k e).val && !decide (route g D (g.a e) (g.b e) vs es).isSome then _ else _) = _
  rw [show decide ((route g D (g.a e) (g.b e) vs es).isSome = true) = (route g D (g.a e) (g.b e) vs es).isSome by simp]
  by_cases hc : Candidate g regions l j e
  · have hh := (eligible_pack g v k regions l j e).mpr hc
    rw [hh]
    cases hr : route g D (g.a e) (g.b e) vs es <;> simp [hc,maskInsert_mask]
  · have hh : eligible (pack g v k regions l,j) (k e).val = false := Bool.eq_false_iff.mpr fun h => hc ((eligible_pack g v k regions l j e).mp h)
    simp [hc,hh]


variable (vs : List V) (es : List E) (hv : ∀ a, a ∈ vs) (he : ∀ e, e ∈ es)
local notation "addT" => addTyped g regions l vs es

theorem add_mono (j : ℕ) (D : Finset E) (e : E) : D ⊆ addT j D e := by
  classical
  unfold addTyped
  split <;> simp

theorem add_provenance (j : ℕ) (D : Finset E) (e : E) {f : E} (hf : f ∈ addT j D e) :
    f ∈ D ∨ Candidate g regions l j f := by
  classical
  unfold addTyped at hf
  split at hf
  · rename_i h
    rcases mem_insert.mp hf with rfl|hf
    · exact Or.inr h.1
    · exact Or.inl hf
  · exact Or.inl hf

include hv he in
theorem add_acyclic (j : ℕ) (D : Finset E) (e : E) (hD : Acyclic g D) : Acyclic g (addT j D e) := by
  classical
  unfold addTyped
  split
  · rename_i h
    obtain ⟨hb,ha,hS⟩ := route_none_seen hv (fun f _ => he f) h.2
    let S := seen g D {g.b e} vs es (Fintype.card V)
    have heS : e ∈ g.cut S := Contraction.mem_cut.mpr (.inr ⟨hb,ha⟩)
    intro A hA hpar
    by_cases hn : e ∈ A
    · have hsole : A ∩ g.cut S = {e} := by
        ext f
        simp only [mem_inter,mem_singleton]
        refine ⟨fun h => ?_,fun h => h ▸ ⟨hn,heS⟩⟩
        rcases mem_insert.mp (hA h.1) with rfl|hf
        · rfl
        · have hh : f ∈ D ∩ g.cut S := mem_inter.mpr ⟨hf,h.2⟩
          rw [hS] at hh
          exact (notMem_empty _ hh).elim
      have hh := hpar S
      rw [hsole,card_singleton] at hh
      norm_num at hh
    · apply hD A _ hpar
      intro f hf
      exact (mem_insert.mp (hA hf)).resolve_left (fun h => hn (h ▸ hf))
  · exact hD

/-- An eligible edge is either chosen or connected by earlier edges.
In either case every cut it crosses has a selected edge. -/
theorem add_covers (j : ℕ) (D : Finset E) (e : E) (hel : Candidate g regions l j e)
    (S : Finset V) (hcross : e ∈ g.cut S) : ∃ f ∈ addT j D e, f ∈ g.cut S := by
  classical
  unfold addTyped
  cases hr : route g D (g.a e) (g.b e) vs es with
  | none => simp [hel,hcross]
  | some rp =>
    obtain ⟨w,p⟩ := rp
    have hpath := (route_sound hr).2
    obtain ⟨hsub,hpar⟩ := togglePath_full hpath (empty_subset D)
    have hs := hpar S
    rw [ite_eq_left (Contraction.mem_cut.mp hcross),empty_inter,card_empty] at hs
    simp only [zero_add,Nat.mod_succ] at hs
    have hn : (togglePath ∅ p ∩ g.cut S).Nonempty := by
      apply card_pos.mp
      omega
    obtain ⟨f,hf⟩ := hn
    exact ⟨f,by simpa [hel] using hsub (mem_inter.mp hf).1,(mem_inter.mp hf).2⟩


def enum {A : Type} {q : ℕ} (a : A ≃ Fin q) : List A := List.ofFn a.symm

theorem enum_complete {A : Type} {q : ℕ} (a : A ≃ Fin q) (x : A) : x ∈ enum a := by
  simp [enum,List.mem_ofFn]; exact ⟨a x,by simp⟩

theorem enum_indices {A : Type} {q : ℕ} (a : A ≃ Fin q) :
    (enum a).map (fun e => (a e).val) = List.range q := by
  apply List.ext_getElem
  · simp [enum]
  · intro i hi hj
    simp [enum]

noncomputable def stageTyped (D : Finset E) (j : ℕ) : Finset E :=
  (enum k).foldl (addT j) D

include hv he in
theorem fold_pack (j : ℕ) (D : Finset E) (xs : List E) :
    (xs.map (fun e => (k e).val)).foldl (add (pack g v k regions l,j)) (mask k D) =
      mask k (xs.foldl (addT j) D) := by
  induction xs generalizing D with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.map_cons,List.foldl_cons,add_pack g v k regions l vs es hv he]
    exact ih _

include hv he in
theorem stage_pack (j : ℕ) (D : Finset E) :
    stage (pack g v k regions l) (mask k D) j = mask k (stageTyped g k regions l vs es D j) := by
  unfold stage stageTyped pack
  rw [netPack_length,← enum_indices k]
  exact fold_pack g v k regions l vs es hv he j D _

include hv he in
theorem fold_levels_pack (D : Finset E) (xs : List ℕ) :
    xs.foldl (stage (pack g v k regions l)) (mask k D) =
      mask k (xs.foldl (stageTyped g k regions l vs es) D) := by
  induction xs generalizing D with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.foldl_cons,stage_pack g v k regions l vs es hv he]
    exact ih _

noncomputable def typed (i : ℕ) : Finset E :=
  (List.range i).foldl (stageTyped g k regions l vs es) ∅

theorem typed_succ (j : ℕ) : typed g k regions l vs es (j+1) =
    stageTyped g k regions l vs es (typed g k regions l vs es j) j := by
  simp [typed,List.range_succ,List.foldl_append]

include hv he in
theorem build_pack : build (pack g v k regions l) = mask k (typed g k regions l vs es (n+1)) := by
  unfold build pack
  rw [netPack_length,netPack_n,emptyMask_mask k]
  exact fold_levels_pack g v k regions l vs es hv he ∅ _


def CoversEdge (D : Finset E) (e : E) : Prop :=
  ∀ S : Finset V, e ∈ g.cut S → ∃ f ∈ D, f ∈ g.cut S

theorem covers_mono {D A : Finset E} {e : E} (h : CoversEdge g D e) (hsub : D ⊆ A) :
    CoversEdge g A e := by
  intro S hs
  obtain ⟨f,hf,hc⟩ := h S hs
  exact ⟨f,hsub hf,hc⟩

include hv he in
theorem fold_props (j : ℕ) (D : Finset E) (xs : List E) (hD : Acyclic g D) :
    let A := xs.foldl (addT j) D
    D ⊆ A ∧ Acyclic g A ∧
      (∀ f ∈ A, f ∈ D ∨ Candidate g regions l j f) ∧
      (∀ e ∈ xs, Candidate g regions l j e → CoversEdge g A e) := by
  induction xs generalizing D with
  | nil => exact ⟨Subset.rfl,hD,fun _ hf => Or.inl hf,by simp⟩
  | cons e xs ih =>
    let D' := addT j D e
    have hs := add_mono g regions l vs es j D e
    obtain ⟨hsub,hac,hprov,hcov⟩ := ih D' (add_acyclic g regions l vs es hv he j D e hD)
    refine ⟨hs.trans hsub,hac,?_,?_⟩
    · intro f hf
      rcases hprov f hf with hf|hf
      · exact add_provenance g regions l vs es j D e hf
      · exact Or.inr hf
    · intro f hf hcan
      rcases List.mem_cons.mp hf with rfl|hf
      · exact covers_mono g (add_covers g regions l vs es j D _ hcan) hsub
      · exact hcov f hf hcan

include hv he in
theorem stage_props (j : ℕ) (D : Finset E) (hD : Acyclic g D) :
    let A := stageTyped g k regions l vs es D j
    D ⊆ A ∧ Acyclic g A ∧
      (∀ f ∈ A, f ∈ D ∨ Candidate g regions l j f) ∧
      (∀ e, Candidate g regions l j e → CoversEdge g A e) := by
  obtain ⟨hs,ha,hp,hc⟩ := fold_props g regions l vs es hv he j D (enum k) hD
  exact ⟨hs,ha,hp,fun e => hc e (enum_complete k e)⟩

/- Every selected edge has a zero-length witness in a previously processed
region; every eligible edge of those regions is covered by the forest. -/
include hv he in
theorem typed_props (i : ℕ) :
    let A := typed g k regions l vs es i
    Acyclic g A ∧
    (∀ e ∈ A, ∃ j < i, Candidate g regions l j e) ∧
    (∀ j < i, ∀ e, Candidate g regions l j e → CoversEdge g A e) := by
  induction i with
  | zero =>
    change Acyclic g (∅ : Finset E) ∧ _
    exact ⟨fun _ h _ => subset_empty.mp h,by simp [typed],by simp⟩
  | succ i ih =>
    rw [typed_succ]
    obtain ⟨hacyc,hprov,hcov⟩ := ih
    obtain ⟨hs,ha,hp,hc⟩ := stage_props g k regions l vs es hv he i _ hacyc
    refine ⟨ha,?_,?_⟩
    · intro e he'
      rcases hp e he' with he'|he'
      · obtain ⟨j,hj,h⟩ := hprov e he'
        exact ⟨j,by omega,h⟩
      · exact ⟨i,by omega,he'⟩
    · intro j hj e hcan
      by_cases hj' : j = i
      · subst j; exact hc e hcan
      · exact covers_mono g (hcov j (by omega) e hcan) hs


include hv he in
theorem typed_mono {i j : ℕ} (h : i ≤ j) :
    typed g k regions l vs es i ⊆ typed g k regions l vs es j := by
  induction h with
  | refl => exact Subset.rfl
  | @step j h ih =>
    rw [typed_succ]
    exact ih.trans (stage_props g k regions l vs es hv he j _
      (typed_props g k regions l vs es hv he j).1).1

include hv he in
theorem build_spec
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hf : Contraction.FreeInterior g U l) :
    ∃ D, build (pack g v k regions l) = mask k D ∧ Acyclic g D ∧
      (∀ e ∈ D, l e = 0) ∧ Contraction.FreeInterior g U (indicator D) := by
  let D := typed g k regions l vs es (n+1)
  obtain ⟨hac,hprov,_⟩ := typed_props g k regions l vs es hv he (n+1)
  refine ⟨D,build_pack g v k regions l vs es hv he,hac,?_,?_⟩
  · intro e he'
    obtain ⟨j,hj,hcan⟩ := hprov e he'
    exact hcan.1
  · intro C hC S hSC hs
    obtain ⟨e,heS,ha,hb,h0⟩ := hf C hC S hSC hs
    let j := C.card
    have hc : j ≤ n := by
      have hc' := card_le_univ C
      rw [Fintype.card_congr v,Fintype.card_fin] at hc'
      exact hc'
    obtain ⟨_,hp,hcover⟩ := typed_props g k regions l vs es hv he (j+1)
    have heCan : Candidate g regions l j e := ⟨h0,C,hC,rfl,ha,hb⟩
    obtain ⟨f,hfD,hfS⟩ := hcover j (by omega) e heCan S heS
    obtain ⟨i,hi,hcan⟩ := hp f hfD
    obtain ⟨_,A,hA,hAi,hfa,hfb⟩ := hcan
    have hAC : A ⊆ C := by
      rcases lam A hA C hC with h|h|h
      · exact h
      · have hh : A.card ≤ C.card := by rw [hAi]; exact Nat.lt_succ_iff.mp hi
        exact (eq_of_subset_of_card_le h hh).symm.subset
      · rcases Contraction.mem_cut.mp hfS with hh|hh
        · exact (disjoint_left.mp h hfa (hSC.le hh.1)).elim
        · exact (disjoint_left.mp h hfb (hSC.le hh.1)).elim
    have hfD' : f ∈ D := typed_mono g k regions l vs es hv he (by omega : j+1 ≤ n+1) hfD
    exact ⟨f,hfS,hAC hfa,hAC hfb,by simp [indicator,hfD']⟩

#print axioms build_pack
#print axioms build_spec
end PCTSP.RuntimeZeroForest
