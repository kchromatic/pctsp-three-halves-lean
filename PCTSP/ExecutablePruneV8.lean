module

public import PCTSP.ExecutableSupplementV7
public import PCTSP.CompactDirectionV7

@[expose] public section

/-!
Cycle cancellation with no parity-cut or optimization oracle. Use the
materialized breadth-first tables of ExecutableSupplementV7 to decide
whether an edge has an alternate walk. Toggling that walk, after removing
the edge itself, preserves all cut parities. The computed set only
shrinks, so a failed deletion leaves a permanent singleton-cut witness.
-/
namespace PCTSP.ExecutablePruneV8
open Finset Model ExecutableSupplementV7
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {F J : Finset E} {T : Finset V}

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem path_reach {u v : V} {p : List E} (h : Path g F u v p) :
    First.Reach g F u v := by
  induction h with
  | refl => exact .refl _
  | step he hends _ ih => exact .step he hends ih

/-- All cuts, including those containing the destination, have the walk's
endpoint parity. Repeated labels cause no difficulty. -/
theorem togglePath_full {u v : V} {p : List E} {I : Finset E}
    (h : Path g F u v p) (hI : I ⊆ F) :
    togglePath I p ⊆ F ∧ ∀ S : Finset V,
      (togglePath I p ∩ g.cut S).card % 2 =
        ((I ∩ g.cut S).card + if (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) then 1 else 0) % 2 := by
  obtain ⟨hs,hp⟩ := togglePath_spec h hI
  refine ⟨hs,fun S => ?_⟩
  by_cases hv : v ∈ S
  · have hc : g.cut Sᶜ = g.cut S := by
      ext e
      simp [Graph.cut,and_comm,or_comm]
    have hh := hp Sᶜ (by simpa using hv)
    rw [hc] at hh
    by_cases hu : u ∈ S <;> simpa [hv,hu] using hh
  · by_cases hu : u ∈ S <;> simpa [hv,hu] using hp S hv

/-- Materialized reachability from u to the singleton root v. -/
def route (g : Graph V E) (F : Finset E) (u v : V)
    (vs : List V) (es : List E) : Option (Route V E) :=
  lookup u (routes g F {v} vs es (Fintype.card V))

omit [Fintype E] in
theorem route_sound {u v w : V} {vs : List V} {es : List E} {p : List E}
    (h : route g F u v vs es = some (w,p)) : w = v ∧ Path g F u v p := by
  obtain ⟨hw,hp,_⟩ := routes_sound g F {v} vs es (Fintype.card V) h
  have hw' := mem_singleton.mp hw
  exact ⟨hw',hw' ▸ hp⟩

theorem route_none_seen {u v : V} {vs : List V} {es : List E}
    (hv : ∀ a, a ∈ vs) (he : ∀ e ∈ F, e ∈ es)
    (h : route g F u v vs es = none) :
    let S := seen g F {v} vs es (Fintype.card V)
    v ∈ S ∧ u ∉ S ∧ F ∩ g.cut S = ∅ := by
  let S := seen g F {v} vs es (Fintype.card V)
  have hvS : v ∈ S := by
    rw [show v ∈ S ↔ (route g F v v vs es).isSome from mem_seen _ _ _ _ _ _ _]
    exact routes_complete g F hv he (.refl v) (mem_singleton_self v)
  have huS : u ∉ S := by
    rw [show u ∈ S ↔ (route g F u v vs es).isSome from mem_seen _ _ _ _ _ _ _]
    simp [h]
  refine ⟨hvS,huS,eq_empty_of_forall_notMem ?_⟩
  intro e hm
  obtain ⟨hef,hcut⟩ := mem_inter.mp hm
  have advance (a b : V) (hab : (g.a e = b ∧ g.b e = a) ∨ (g.a e = a ∧ g.b e = b))
      (ha : a ∈ S) : b ∈ S := by
    have hh : (route g F a v vs es).isSome :=
      (mem_seen g F {v} vs es (Fintype.card V) a).mp ha
    cases hr : route g F a v vs es with
    | none => simp [hr] at hh
    | some res =>
      obtain ⟨root,p⟩ := res
      obtain ⟨_,hpath⟩ := route_sound hr
      have reach : First.Reach g F b v := .step hef hab (path_reach hpath)
      exact (mem_seen g F {v} vs es (Fintype.card V) b).mpr
        (routes_complete g F hv he reach (mem_singleton_self v))
  rcases Contraction.mem_cut.mp hcut with hc|hc
  · exact hc.2 (advance (g.a e) (g.b e) (.inr ⟨rfl,rfl⟩) hc.1)
  · exact hc.2 (advance (g.b e) (g.a e) (.inl ⟨rfl,rfl⟩) hc.1)

theorem route_none_cut {u v : V} {vs : List V} {es : List E}
    (hv : ∀ a, a ∈ vs) (he : ∀ e ∈ F, e ∈ es)
    (h : route g F u v vs es = none) :
    ∃ S : Finset V, v ∈ S ∧ u ∉ S ∧ F ∩ g.cut S = ∅ :=
  ⟨_,route_none_seen hv he h⟩

/-- If e lies on a cycle, remove it and toggle a walk between its endpoints
in the remaining edges. Only one materialized BFS table is needed. -/
def eraseCycle (g : Graph V E) (vs : List V) (es : List E)
    (J : Finset E) (e : E) : Finset E :=
  if e ∈ J then
    match route g (J.erase e) (g.a e) (g.b e) vs es with
    | none => J
    | some rp => togglePath (J.erase e) rp.2
  else J

theorem eraseCycle_spec (vs : List V) (es : List E)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) (hj : Join g T J) (e : E) :
    let Q := eraseCycle g vs es J e
    Q ⊆ J ∧ Join g T Q ∧ (e ∈ Q → ∃ S, Q ∩ g.cut S = {e}) := by
  unfold eraseCycle
  split
  next hmem =>
    split
    next h =>
      obtain ⟨S,hb,ha,hS⟩ := route_none_cut hv (fun f _ => he f) h
      have hce := Contraction.mem_cut.mpr (Or.inr ⟨hb,ha⟩)
      refine ⟨Subset.rfl,hj,fun _ => ⟨S,?_⟩⟩
      ext f
      constructor
      · intro hf
        by_contra hn
        have hne : f ≠ e := fun h' => hn (mem_singleton.mpr h')
        have h' : f ∈ J.erase e ∩ g.cut S :=
          mem_inter.mpr ⟨mem_erase.mpr ⟨hne,(mem_inter.mp hf).1⟩,(mem_inter.mp hf).2⟩
        rw [hS] at h'
        exact notMem_empty _ h'
      · rintro hf
        rw [mem_singleton.mp hf]
        exact mem_inter.mpr ⟨hmem,hce⟩
    next p h =>
      obtain ⟨w,walk⟩ := p
      obtain ⟨_,hp⟩ := route_sound h
      obtain ⟨hs,ht⟩ := togglePath_full hp (Subset.refl (J.erase e))
      refine ⟨hs.trans (erase_subset _ _),?_,fun h => (notMem_erase e J (hs h)).elim⟩
      intro S
      rw [ht S]
      have hcut : ((g.a e ∈ S ∧ g.b e ∉ S) ∨ (g.b e ∈ S ∧ g.a e ∉ S)) ↔ e ∈ g.cut S :=
        Contraction.mem_cut.symm
      rw [show (if (g.a e ∈ S ∧ g.b e ∉ S) ∨ (g.b e ∈ S ∧ g.a e ∉ S) then 1 else 0) =
        (if e ∈ g.cut S then 1 else 0 : ℕ) by simp [hcut]]
      by_cases hc : e ∈ g.cut S
      · have hh : J.erase e ∩ g.cut S = (J ∩ g.cut S).erase e := by
          ext f
          simp [and_assoc]
        rw [if_pos hc,hh,card_erase_add_one (mem_inter.mpr ⟨hmem,hc⟩)]
        exact hj S
      · have hh : J.erase e ∩ g.cut S = J ∩ g.cut S := by
          ext f
          by_cases hfe : f = e <;> simp [hfe,hc]
        rw [if_neg hc,hh,add_zero]
        exact hj S
  next hn => exact ⟨Subset.rfl,hj,fun h => (hn h).elim⟩

/-- The scan uses the caller's edge ordering and never inserts an edge
not present in the current set. -/
def scan (g : Graph V E) (vs : List V) (es : List E) : List E → Finset E → Finset E
  | [], J => J
  | e::tail, J => scan g vs es tail (eraseCycle g vs es J e)

theorem scan_spec (vs : List V) (es xs : List E) (hv : ∀ v, v ∈ vs)
    (he : ∀ e, e ∈ es) (hj : Join g T J) :
    let Q := scan g vs es xs J
    Q ⊆ J ∧ Join g T Q ∧
      ∀ e ∈ Q, e ∈ xs → ∃ S : Finset V, Q ∩ g.cut S = {e} := by
  induction xs generalizing J with
  | nil => simp [scan,hj]
  | cons e tail ih =>
    obtain ⟨hs,hg,hw⟩ := eraseCycle_spec vs es hv he hj e
    obtain ⟨hs',hg',hw'⟩ := ih hg
    refine ⟨hs'.trans hs,hg',?_⟩
    intro f hf hx
    rcases List.mem_cons.mp hx with rfl|hx
    · obtain ⟨S,hS⟩ := hw (hs' hf)
      refine ⟨S,Subset.antisymm ?_ ?_⟩
      · rw [← hS]
        exact inter_subset_inter hs' (Subset.refl _)
      · have hf' : f ∈ eraseCycle g vs es J f ∩ g.cut S := by rw [hS]; simp
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hf,(mem_inter.mp hf').2⟩)
    · exact hw' f hf hx

/-- No oracle is required to meet the PruneRule; the number of BFS tables
is at most the length of the supplied edge enumeration. -/
def prune (g : Graph V E) (vs : List V) (es : List E) (J : Finset E) : Finset E :=
  scan g vs es es J

theorem prune_spec (g : Graph V E) (T : Finset V) (vs : List V) (es : List E)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) :
    CompactDirections.PruneRule g T (prune g vs es) := by
  intro J hj
  obtain ⟨hs,hg,hw⟩ := scan_spec vs es es hv he hj
  refine ⟨hs,hg,?_⟩
  intro I hsub hi
  apply Subset.antisymm hsub
  intro e heQ
  by_contra hn
  obtain ⟨S,hS⟩ := hw e heQ (he e)
  change prune g vs es J ∩ g.cut S = {e} at hS
  have hnil : I ∩ g.cut S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro f hf
    have hf' : f ∈ prune g vs es J ∩ g.cut S :=
      mem_inter.mpr ⟨hsub (mem_inter.mp hf).1,(mem_inter.mp hf).2⟩
    rw [hS] at hf'
    exact hn ((mem_singleton.mp hf') ▸ (mem_inter.mp hf).1)
  have h1 := hg S
  have h2 := hi S
  change (prune g vs es J ∩ g.cut S).card % 2 = _ at h1
  rw [hS,card_singleton] at h1
  rw [hnil,card_empty] at h2
  omega

end PCTSP.ExecutablePruneV8
