module

public import PCTSP.EJIntegral

@[expose] public section

/-!
A deterministic pruning algorithm for an odd-cut cover. It uses one
supplied exact odd-cut feasibility test per scanned edge. Failed deletions
supply cut witnesses which remain valid after further deletions; therefore
the existing EJ witness lemma applies without a powerset search.

The query count is explicit; polynomial bit time for the test itself is
not asserted in this file.
-/
namespace PCTSP.JoinPrune
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {T : Finset V}

/-- The list is the order in which the caller supplies the edge labels.
The second returned component counts calls to the test. -/
def scan (test : Finset E → Bool) : List E → Finset E → Finset E × ℕ
  | [], H => (H,0)
  | e::es, H =>
      let H' := if test (H.erase e) then H.erase e else H
      let q := scan test es H'
      (q.1,q.2+1)

def Exact (g : Graph V E) (T : Finset V) (test : Finset E → Bool) : Prop :=
  ∀ H, test H = true ↔ EJ.Covers g T H

private theorem failed_witness {H : Finset E} {e : E}
    (hcov : EJ.Covers g T H) (hn : ¬ EJ.Covers g T (H.erase e)) :
    ∃ S, oddCut T S ∧ H ∩ g.cut S = {e} := by
  classical
  unfold EJ.Covers at hn
  push_neg at hn
  obtain ⟨S,hs,hno⟩ := hn
  have only (f : E) (hf : f ∈ H ∩ g.cut S) : f = e := by
    obtain ⟨hh,hc⟩ := mem_inter.mp hf
    by_contra hne
    have hf' := mem_inter.mpr ⟨mem_erase.mpr ⟨hne,hh⟩,hc⟩
    rw [hno] at hf'
    simpa using hf'
  obtain ⟨f,hf⟩ := hcov S hs
  have he : e ∈ H ∩ g.cut S := only f hf ▸ hf
  exact ⟨S,hs,Subset.antisymm (fun a ha => mem_singleton.mpr (only a ha))
    (singleton_subset_iff.mpr he)⟩

private theorem witness_subset {H J : Finset E} {e : E} {S : Finset V}
    (hsub : J ⊆ H) (he : e ∈ J) (hw : H ∩ g.cut S = {e}) :
    J ∩ g.cut S = {e} := by
  apply Subset.antisymm
  · intro f hf
    rw [← hw]
    exact mem_inter.mpr ⟨hsub (mem_inter.mp hf).1,(mem_inter.mp hf).2⟩
  · apply singleton_subset_iff.mpr
    have hh : e ∈ H ∩ g.cut S := by rw [hw]; simp
    exact mem_inter.mpr ⟨he,(mem_inter.mp hh).2⟩

/-- Only subsets of the original cover are visited. Each retained scanned
edge has an odd cut on which it is the only retained crossing edge. -/
theorem scan_spec {test : Finset E → Bool} (ht : Exact g T test)
    (xs : List E) (H : Finset E) (hcov : EJ.Covers g T H) :
    let q := scan test xs H
    q.1 ⊆ H ∧ EJ.Covers g T q.1 ∧ q.2 = xs.length ∧
      ∀ e ∈ q.1, e ∈ xs → ∃ S, oddCut T S ∧ q.1 ∩ g.cut S = {e} := by
  induction xs generalizing H with
  | nil => simp [scan,hcov]
  | cons e es ih =>
    let H' := if test (H.erase e) then H.erase e else H
    have hsub : H' ⊆ H := by unfold H'; split <;> first | exact erase_subset _ _ | exact Subset.rfl
    have h' : EJ.Covers g T H' := by
      unfold H'
      split
      · next h => exact (ht _).mp h
      · exact hcov
    obtain ⟨hs,hg,hn,hw⟩ := ih H' h'
    change (scan test es H').1 ⊆ H ∧ EJ.Covers g T (scan test es H').1 ∧
      (scan test es H').2 + 1 = (e::es).length ∧ _
    refine ⟨hs.trans hsub,hg,by simp [hn],?_⟩
    intro f hf hx
    rcases List.mem_cons.mp hx with hfe|hfe
    · subst f
      have hno : ¬ EJ.Covers g T (H.erase e) := by
        intro hcov'
        have hh := (ht _).mpr hcov'
        have hmem := hs hf
        rw [show H' = H.erase e by simp [H',hh]] at hmem
        exact (notMem_erase e H) hmem
      obtain ⟨S,hS,hW⟩ := failed_witness hcov hno
      exact ⟨S,hS,witness_subset (hs.trans hsub) hf hW⟩
    · exact hw _ hf hfe

/-- A supplied complete nonrepeating edge order implements pruning with
at most `|E|` odd-cut tests. It produces a join of no larger cost. -/
theorem scan_join {test : Finset E → Bool} (ht : Exact g T test)
    (xs : List E) (hn : xs.Nodup) (he : ∀ e, e ∈ xs)
    (H : Finset E) (hcov : EJ.Covers g T H) (c : E → ℚ) (hc : ∀ e, 0 ≤ c e) :
    let q := scan test xs H
    q.1 ⊆ H ∧ Join g T q.1 ∧
      cost c (ind q.1) ≤ cost c (ind H) ∧ q.2 ≤ Fintype.card E := by
  obtain ⟨hs,hg,hcnt,hw⟩ := scan_spec ht xs H hcov
  refine ⟨hs,EJ.join_of_witnesses hg (fun e h => hw e h (he e)),?_,?_⟩
  · rw [cost_ind,cost_ind]
    exact sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => hc e)
  · rw [hcnt,← List.toFinset_card_of_nodup hn]
    exact card_le_univ _

end PCTSP.JoinPrune

