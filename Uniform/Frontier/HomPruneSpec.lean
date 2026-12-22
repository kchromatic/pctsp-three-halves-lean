module

public import Uniform.Frontier.HomPrune

@[expose] public section


/-!
A rejected deletion remains impossible on every smaller support. At
the end of the scan every surviving variable is therefore positive
in every normalized solution of the restricted system.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time BinarySystem Finset
open Prune (colsRows disabled)

variable {I J : Type} (cols : List I) (rows : List J) (M : I → J → ℤ)

private theorem map_cols {α : Type} {f : ℕ → α} {g : I → α}
    (h : ∀ i : Fin cols.length, f i.val = g (cols.get i)) :
    (List.range cols.length).map f = cols.map g := by
  rw [Codec.tabulate (g := g ∘ cols.get) h, ← List.map_ofFn,List.ofFn_get]

variable [DecidableEq I]

theorem pruneQuery_spec (hc : cols.Nodup) (S : Finset I) :
    pruneQuery (encode cols rows M) (disabled cols S) =
      encode cols (colsRows rows cols) (restrict M S) := by
  simp only [pruneQuery,encode,colsRows,ScheduleData.both,List.map_append,List.map_map,
    Function.comp_def,restrict,Sum.elim_inl,Sum.elim_inr,Prune.diagonal]
  refine congrArg (fun ds => (cols.length,(rows.map fun j => cols.map fun i => M i j) ++ ds)) ?_
  apply map_cols
  intro i
  apply map_cols
  intro j
  have he : cols[j.val] = cols[i.val] ↔ i.val = j.val := by
    change cols.get j = cols.get i ↔ _
    rw [(List.nodup_iff_injective_get.mp hc).eq_iff,Fin.ext_iff,eq_comm]
  unfold disabled
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map]
  by_cases h : i.val = j.val
  · have h' : i = j := Fin.ext h
    subst j
    simp
  · simp [he,h]

variable [Fintype I] [Fintype J] [Nonempty I]
    {oracle : Data → Bool} (hd : Decides oracle)
    (hc : cols.Nodup) (mc : ∀ i, i ∈ cols)
    (hr : rows.Nodup) (mr : ∀ j, j ∈ rows)

include hd hc mc hr mr

theorem pruneTest (S : Finset I) :
    oracle (pruneQuery (encode cols rows M) (disabled cols S)) = true ↔ possible M S := by
  obtain ⟨hn,hm⟩ := Prune.colsRows_enum cols rows hc mc hr mr
  rw [pruneQuery_spec cols rows M hc,hd _ _ _ hc mc hn hm]
  exact exists_congr fun _ => restrict_iff

theorem pruneScan_spec (hf : ∃ x, Normal M x) (n : ℕ) (hn : n ≤ cols.length) :
    ∃ S, possible M S ∧
      (∀ x, Normal M x → pos x ⊆ S → ∀ i : Fin cols.length,
        i.val < n → cols.get i ∈ S → cols.get i ∈ pos x) ∧
      (pruneStep oracle (encode cols rows M))^[n] (0,List.replicate cols.length false) =
        (n,disabled cols S) := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := hf
    exact ⟨univ,⟨x,hx,subset_univ _⟩,by simp,by rw [Prune.disabled_all]; rfl⟩
  | succ n ih =>
    obtain ⟨S,hS,hpos,he⟩ := ih (by omega)
    let k : Fin cols.length := ⟨n,hn⟩
    let T := S.erase (cols.get k)
    rw [Function.iterate_succ_apply',he]
    have hm : (disabled cols S).set n true = disabled cols T := Prune.disabled_set cols hc S k
    have ht := pruneTest cols rows M hd hc mc hr mr T
    by_cases h : possible M T
    · refine ⟨T,h,?_,?_⟩
      · intro x hx hsub i hi hit
        obtain ⟨hne,hiS⟩ := mem_erase.mp hit
        have hlt : i.val < n := by
          have hdiff : i.val ≠ n := fun e => hne (congrArg cols.get (Fin.ext e))
          omega
        exact hpos x hx (Subset.trans hsub (erase_subset _ _)) i hlt hiS
      · simp only [pruneStep,hm,ht.mpr h,ite_true]
    · refine ⟨S,hS,?_,?_⟩
      · intro x hx hsub i hi hiS
        by_cases hlt : i.val < n
        · exact hpos x hx hsub i hlt hiS
        have hik : i = k := Fin.ext (by change i.val = n; omega)
        rw [hik]
        by_contra hb
        exact h ⟨x,hx,fun j hj => mem_erase.mpr
          ⟨fun hje => hb (hje ▸ hj),hsub hj⟩⟩
      · simp only [pruneStep,hm,ht,h,ite_false]

theorem prune_spec (hf : ∃ x, Normal M x) :
    ∃ S, possible M S ∧
      (∀ x, Normal M x → pos x ⊆ S → ∀ i ∈ S, i ∈ pos x) ∧
      prune oracle (encode cols rows M) = encode cols (colsRows rows cols) (restrict M S) := by
  obtain ⟨S,hS,hpos,he⟩ := pruneScan_spec cols rows M hd hc mc hr mr hf cols.length le_rfl
  refine ⟨S,hS,?_,?_⟩
  · intro x hx hsub i hi
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (mc i)
    exact hpos x hx hsub k k.isLt hi
  · rw [prune,show (encode cols rows M).1 = cols.length from rfl,he]
    exact pruneQuery_spec cols rows M hc S

#print axioms prune_spec
end WTAP.Frontier.Hom
