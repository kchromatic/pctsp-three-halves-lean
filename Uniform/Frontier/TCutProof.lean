module

public import Uniform.Frontier.TCutRun
public import Uniform.Frontier.TCutTime

@[expose] public section

/-!
The stack machine realizes the odd and even uncrossing recurrences.
A completed subtree uses at most four instructions per internal node
plus one. Its computation leaves the rest of the stack intact.
-/
namespace WTAP.Frontier.ParityCut
open WTAP.Time WTAP.Local.Separation Flow Finset

variable {V K : Type} {n m : ℕ} [LinearOrder V]
    (G : Graph V K) (w : K → ℕ) (v : V ≃ Fin n) (k : K ≃ Fin m)

def Computes (T : Finset V) (R : TCut.Result V) : Prop :=
  ∃ d ≤ 4 * R.calls + 1, ∀ (fs : List Frame) (x : Mask),
    (tick (encode G w v k))^[d] (call (Flow.mask v T) :: fs,x) =
      (fs,Flow.mask v R.shore)

variable [Fintype K] {T A : Finset V} {s t : V} (hn : T.Nonempty)
    (hs : first (Flow.mask v T) = (v s).val) (ht : second (Flow.mask v T) = (v t).val)
    (ha : pair (encode G w v k) (Flow.mask v T) = Flow.mask v A)

include hn hs ht ha in
theorem computes_odd (ho : (T ∩ A).card % 2 = 1) {R : TCut.Result V}
    (h : Computes G w v k ((T.erase s).erase t) R) :
    Computes G w v k T (TCut.oddStep (TCut.value G w) A ((T.erase s).erase t) R) := by
  obtain ⟨d,hb,h⟩ := h
  refine ⟨d+2,?_,?_⟩
  · change d + 2 ≤ 4 * (R.calls + 1) + 1
    omega
  · intro fs x
    rw [Function.iterate_succ_apply,tick_call G w v k ha hn,ite_eq_left ho,
      remove_mask v hs ht,Function.iterate_succ_apply',h]
    exact tick_finish G w v k hs ht ha R fs

variable [Fintype V]

include hn hs ht ha in
theorem computes_even (ho : ¬ (T ∩ A).card % 2 = 1) {R Q : TCut.Result V}
    (h : Computes G w v k (T ∩ A) R) (h' : Computes G w v k (T ∩ Aᶜ) Q) :
    Computes G w v k T (TCut.evenStep (TCut.value G w) A s t R Q) := by
  obtain ⟨i,hi,h⟩ := h
  obtain ⟨j,hj,h'⟩ := h'
  refine ⟨j+(i+1)+2,?_,?_⟩
  · change j+(i+1)+2 ≤ 4 * (R.calls + Q.calls + 1) + 1
    omega
  · intro fs x
    rw [Function.iterate_succ_apply,tick_call G w v k ha hn,ite_eq_right ho,
      Function.iterate_succ_apply',Function.iterate_add_apply,
      Function.iterate_succ_apply' _ i,h,tick_fork G w v k ha,h']
    exact tick_merge G w v k hs ht ha R Q fs

variable [DecidableEq K]

theorem run_spec (U : Finset V) (he : Even U.card) :
    ∃ R, TCut.Spec (TCut.value G w) U R ∧ Computes G w v k U R := by
  obtain ⟨ask,hask,hcut⟩ := min_cut G w v k
  rw [← TCut.value_eq] at hask
  have hf := TCut.value_submod G w
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|h
    · subst U
      exact ⟨⟨∅,0⟩,by simp [TCut.Spec],1,le_rfl,fun fs x => tick_empty G w v k fs x⟩
    rw [Nat.even_iff] at he
    have hu := Finset.card_pos.mpr h
    obtain ⟨s,hs,t,ht,hne,es,et⟩ := select_pair v U (by omega)
    let A := ask s t
    have hm : TCut.PairMin (TCut.value G w) s t A := hask s t hne
    have ha : pair (encode G w v k) (Flow.mask v U) = Flow.mask v A := by
      rw [pair,es,et]
      change fit n (cut (query G w v k s t)) = _
      rw [hcut,fit_mask]
    by_cases ho : (U ∩ A).card % 2 = 1
    · have hsub : (U.erase s).erase t ⊂ U :=
        ⟨Subset.trans (erase_subset _ _) (erase_subset _ _),
          fun hle => (notMem_erase _ _) (hle ht)⟩
      have hd := TCut.delete_size hs ht hne
      obtain ⟨R,hr,hc⟩ := ih _ hsub (Nat.even_iff.mpr (by omega))
      exact ⟨_,TCut.oddStep_spec hf hs ht hne hm (Nat.odd_iff.mpr ho) hr,
        computes_odd G w v k h es et ha ho hc⟩
    · have hl : U ∩ A ⊂ U :=
        ⟨inter_subset_left,fun hle => hm.2.1 (mem_inter.mp (hle ht)).2⟩
      have hr : U ∩ Aᶜ ⊂ U :=
        ⟨inter_subset_left,fun hle => (mem_compl.mp (mem_inter.mp (hle hs)).2) hm.1⟩
      have hp := TCut.partition U A
      have h₁ : Even (U ∩ A).card := Nat.even_iff.mpr (by omega)
      have h₂ : Even (U ∩ Aᶜ).card := Nat.even_iff.mpr (by omega)
      obtain ⟨R,hR,cr⟩ := ih _ hl h₁
      obtain ⟨Q,hQ,cq⟩ := ih _ hr h₂
      exact ⟨_,TCut.evenStep_spec hf hs ht hm h₁ h₂ hR hQ,
        computes_even G w v k h es et ha ho cr cq⟩

/-- A minimum odd terminal cut in an integer-capacitated multigraph.
The only promise is existence of a T-cut. -/
theorem minimum_spec (hex : ∃ U, G.tCut U) :
    ∃ U, G.IntMinimum w U ∧
      minimum (encode G w v k,Flow.mask v G.terminals) = Flow.mask v U := by
  have hn : G.terminals.Nonempty := by
    obtain ⟨U,h⟩ := hex
    by_contra ht
    simp [Graph.tCut,not_nonempty_iff_eq_empty.mp ht] at h
  obtain ⟨R,hR,d,hd,run⟩ := run_spec G w v k G.terminals G.even
  refine ⟨R.shore,?_,?_⟩
  · change TCut.Best (G.intCapacity w) G.terminals R.shore
    rw [← TCut.value_eq]
    exact hR.1 hn
  · have hc : G.terminals.card ≤ n := (card_le_univ G.terminals).trans_eq (card_eq v)
    have hbound := hR.2
    have hfuel : 4*n+1 = (4*n+1-d)+d := by omega
    change ((tick (encode G w v k))^[4*n+1] ([call (Flow.mask v G.terminals)],[])).2 = _
    rw [hfuel,Function.iterate_add_apply,run]
    have hfix : tick (encode G w v k) ([],Flow.mask v R.shore) = ([],Flow.mask v R.shore) := rfl
    rw [Function.iterate_fixed hfix]

#print axioms minimum_spec
end WTAP.Frontier.ParityCut
