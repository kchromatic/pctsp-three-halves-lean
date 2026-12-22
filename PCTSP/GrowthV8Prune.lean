module

public import PCTSP.ExecutableSupplementV7

@[expose] public section

/-! Deterministic rooted forest pruning with the original restriction
certificate. Each successful query removes a nonempty vertex set. -/
namespace PCTSP.ExecutableGrowthV8
open Finset Scan
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {R : Finset V}
def prune {W : Finset V} {D : Finset E}
    (frozen : Finset V → Prop) [DecidablePred frozen] (candidates : List (Finset V))
    (covers : ∀ S, frozen S → S ∈ candidates) (hR : R ⊆ W) (h : Rooted g W R D) :
    {out : Finset V × Finset E // Pruned g W R D frozen out.1 out.2} := by
  let bad (S : Finset V) := decide (frozen S ∧ Disjoint S R ∧ ¬ Disjoint S W ∧ (D ∩ g.cut S).card ≤ 1)
  match answer : candidates.find? bad with
  | none =>
    have done (S : Finset V) (hs : frozen S) (hr : Disjoint S R) (hw : ¬ Disjoint S W) :
        2 ≤ (D ∩ g.cut S).card := by
      have hn := List.find?_eq_none.mp answer S (covers S hs)
      by_contra hle
      have hle' : (D ∩ g.cut S).card ≤ 1 := by omega
      have hb : bad S = true := by simp [bad,hs,hr,hw,hle']
      simp [hb] at hn
    exact ⟨(W,D), hR, Subset.refl _, Subset.refl _, h,
      fun _ _ _ F hF hroot => ⟨F,Subset.refl _,hF,hroot⟩,done,
      fun _ hv hn => False.elim (hn hv)⟩
  | some S =>
    have cert : frozen S ∧ Disjoint S R ∧ ¬ Disjoint S W ∧ (D ∩ g.cut S).card ≤ 1 := by
      have hb := List.find?_some answer
      simpa [bad] using hb
    have hs := cert.1
    have hr := cert.2.1
    have hw := cert.2.2.1
    have hone := cert.2.2.2
    have hR' : R ⊆ W \ S := fun v hv =>
      mem_sdiff.mpr ⟨hR hv,fun hm => disjoint_left.mp hr hm hv⟩
    have smaller : (W \ S).card < W.card := by
      obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp hw
      exact card_lt_card ⟨sdiff_subset, fun hsub => (mem_sdiff.mp (hsub hw)).2 hv⟩
    let o := prune frozen candidates covers hR' (h.erase hr hone)
    let K := o.val.1
    let B := o.val.2
    have p := o.property
    refine ⟨(K,B),p.marks,Subset.trans p.sub sdiff_subset, Subset.trans p.edges (keep_sub _ _ _),
      p.rooted,?_,p.boundary,?_⟩
    · intro R' hrk hrr F hF hroot
      have hs' : Disjoint S R' := by
        refine disjoint_left.mpr fun v hvs hvr => ?_
        exact (mem_sdiff.mp (p.sub (hrk hvr))).2 hvs
      have hcard : (F ∩ g.cut S).card ≤ 1 :=
        (card_le_card (inter_subset_inter hF (Subset.refl _))).trans (by omega)
      obtain ⟨B',hb,hb',hroot'⟩ :=
        p.restr _ hrk hrr _ (keep_mono _ _ hF) (hroot.erase hs' hcard)
      exact ⟨B',Subset.trans hb (keep_sub _ _ _),hb',hroot'⟩
    · intro v hv hn
      by_cases hvs : v ∈ S
      · exact ⟨S,hs,hr,hvs,disjoint_left.mpr fun u hu hk => (mem_sdiff.mp (p.sub hk)).2 hu⟩
      · exact p.removed v (mem_sdiff.mpr ⟨hv,hvs⟩) hn
termination_by W.card
decreasing_by exact smaller


end PCTSP.ExecutableGrowthV8

namespace PCTSP.ExecutableGrowthV8
open Finset Scan ExecutableSupplementV7
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {Q R W : Finset V} {D : Finset E} {fam : Finset (Finset V)}

/-- Enumerate exactly the historical components by a traversal of the
retained tree data. -/
def historySets {W : Finset V} {D : Finset E} {fam : Finset (Finset V)}
    (h : HistoryData g Q W D fam) : List (Finset V) :=
  match h with
  | .start W _ => [W]
  | @HistoryData.merge _ _ _ _ _ _ A B _ _ _ _ p q _ _ _ =>
    (A ∪ B) :: historySets p ++ historySets q

omit [Fintype E] in
theorem historySets_mem (h : HistoryData g Q W D fam) (S : Finset V) :
    S ∈ historySets h ↔ S ∈ fam := by
  induction h with
  | start W h => simp [historySets]
  | merge p q d e cross ih jh => simp [historySets,ih,jh]

omit [DecidableEq E] in
private theorem castType_edges {fam' : Finset (Finset V)} {W' : Finset V} {D' : Finset E}
    (he : ScanOutput g fam W R D = ScanOutput g fam' W' R D')
    (hf : fam = fam') (hw : W = W') (hd : D = D')
    (o : ScanOutput g fam W R D) : (he ▸ o : ScanOutput g fam' W' R D').edges = o.edges := by
  subst fam'; subst W'; subst D'; rfl

/-- A scan of a history containing just one root keeps the whole tree. -/
theorem scan_full (h : HistoryData g Q W D fam) (R : Finset V)
    (hQ : Q ⊆ R) (hit : ¬ Disjoint W R) (single : (W ∩ R).card ≤ 1) :
    (h.scan R hQ hit).edges = D := by
  induction h generalizing R with
  | start W h => rfl
  | @merge A B DA DB ls rs p q d e cross ih jh =>
    have hsingleA : (A ∩ R).card ≤ 1 :=
      (card_le_card (inter_subset_inter subset_union_left (Subset.refl _))).trans single
    have hsingleB : (B ∩ R).card ≤ 1 :=
      (card_le_card (inter_subset_inter subset_union_right (Subset.refl _))).trans single
    rw [HistoryData.scan.eq_2]
    dsimp only
    split
    · rename_i ha
      let x := if g.a e ∈ A then g.a e else g.b e
      have hm : A ∩ insert x R ⊆ {x} := by
        intro w hw
        obtain ⟨hwa,hwr⟩ := mem_inter.mp hw
        exact mem_singleton.mpr ((mem_insert.mp hwr).resolve_right (disjoint_left.mp ha hwa))
      have hn : (A ∩ insert x R).card ≤ 1 := (card_le_card hm).trans (by simp)
      change insert e ((p.scan (insert x R) _ _).edges ∪ (q.scan R _ _).edges) = _
      rw [ih _ _ _ hn,jh _ _ _ hsingleB]
    · rename_i ha
      split
      · rename_i hb
        let y := if g.a e ∈ A then g.b e else g.a e
        have hm : B ∩ insert y R ⊆ {y} := by
          intro w hw
          obtain ⟨hwb,hwr⟩ := mem_inter.mp hw
          exact mem_singleton.mpr ((mem_insert.mp hwr).resolve_right (disjoint_left.mp hb hwb))
        have hn : (B ∩ insert y R).card ≤ 1 := (card_le_card hm).trans (by simp)
        -- The cast exchanging the children does not alter the edge set.
        simp (disch := simp [union_comm]) only [Eq.mpr,castType_edges]
        change insert e ((q.scan (insert y R) _ _).edges ∪ (p.scan R _ _).edges) = _
        rw [jh _ _ _ hn,ih _ _ _ hsingleA,union_comm]
      · rename_i hb
        obtain ⟨v,hv,hvr⟩ := not_disjoint_iff.mp ha
        obtain ⟨w,hw,hwr⟩ := not_disjoint_iff.mp hb
        have h := card_le_one.mp single v (mem_inter.mpr ⟨mem_union_left _ hv,hvr⟩)
          w (mem_inter.mpr ⟨mem_union_right _ hw,hwr⟩)
        exact (disjoint_left.mp d hv (h.symm ▸ hw)).elim

end PCTSP.ExecutableGrowthV8
