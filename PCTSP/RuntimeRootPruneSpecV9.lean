module

public import PCTSP.GrowthV8Trace

@[expose] public section

/-! A bounded synchronous iteration of the actual rooted pruning rule.
The list consists of frozen sets, so no search over arbitrary subsets is used. -/
namespace PCTSP.RuntimeRootPrune
open Finset Scan
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (R : Finset V)

abbrev TypedState (V E : Type) := Finset V × Finset E

def typedBad (s : TypedState V E) (S : Finset V) : Bool :=
  decide (Disjoint S R ∧ ¬ Disjoint S s.1 ∧ (s.2 ∩ g.cut S).card ≤ 1)

def typedStep (ls : List (Finset V)) (s : TypedState V E) : TypedState V E :=
  match ls.find? (typedBad g R s) with
  | none => s
  | some S => (s.1 \ S, keep g s.2 S)

def finish (ls : List (Finset V)) (fuel : ℕ) (s : TypedState V E) :=
  (typedStep g R ls)^[fuel] s

private theorem done (ls : List (Finset V)) (frozen : Finset V → Prop)
    (covers : ∀ S, S ∈ ls ↔ frozen S) {W : Finset V} {D : Finset E}
    (hR : R ⊆ W) (h : Rooted g W R D)
    (hbad : ls.find? (typedBad g R (W,D)) = none) : Pruned g W R D frozen W D := by
    refine ⟨hR,Subset.refl _,Subset.refl _,h,fun _ _ _ F hF hroot => ⟨F,Subset.refl _,hF,hroot⟩,?_,?_⟩
    · intro S hs hr hw
      have hh := List.find?_eq_none.mp hbad S ((covers S).mpr hs)
      by_contra hb
      have hl : (D ∩ g.cut S).card ≤ 1 := by omega
      simp [typedBad,hr,hw,hl] at hh
    · intro v hv hn; exact (hn hv).elim

theorem finish_spec (ls : List (Finset V)) (frozen : Finset V → Prop)
    (covers : ∀ S, S ∈ ls ↔ frozen S) (fuel : ℕ) {W : Finset V} {D : Finset E}
    (hn : W.card ≤ fuel) (hR : R ⊆ W) (h : Rooted g W R D) :
    let o := finish g R ls fuel (W,D)
    Pruned g W R D frozen o.1 o.2 := by
  induction fuel generalizing W D with
  | zero =>
    have he : W = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    have hb : ls.find? (typedBad g R (W,D)) = none := by
      apply List.find?_eq_none.mpr
      intro S _
      simp [typedBad,he]
    simpa [finish] using done g R ls frozen covers hR h hb
  | succ k ih =>
    rcases hb : ls.find? (typedBad g R (W,D)) with _|S
    · have hfixed : typedStep g R ls (W,D) = (W,D) := by simp [typedStep,hb]
      have hh : ∀ n : ℕ, (typedStep g R ls)^[n] (W,D) = (W,D) := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply',ih,hfixed]
      simpa only [finish,hh] using done g R ls frozen covers hR h hb
    · have cert : Disjoint S R ∧ ¬ Disjoint S W ∧ (D ∩ g.cut S).card ≤ 1 := by
        simpa [typedBad] using List.find?_some hb
      obtain ⟨hr,hw,hone⟩ := cert
      have hs : frozen S := (covers S).mp (List.mem_of_find?_eq_some hb)
      have hR' : R ⊆ W \ S := fun v hv =>
        mem_sdiff.mpr ⟨hR hv,fun hm => disjoint_left.mp hr hm hv⟩
      have smaller : (W \ S).card < W.card := by
        obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp hw
        exact card_lt_card ⟨sdiff_subset, fun hsub => (mem_sdiff.mp (hsub hw)).2 hv⟩
      let o := finish g R ls k (W \ S, keep g D S)
      have p : Pruned g (W \ S) R (keep g D S) frozen o.1 o.2 :=
        ih (by omega) hR' (h.erase hr hone)
      have hout : finish g R ls (k+1) (W,D) = o := by
        unfold finish o
        simp [Function.iterate_succ_apply,typedStep,hb,finish]
      rw [hout]
      refine ⟨p.marks,Subset.trans p.sub sdiff_subset,Subset.trans p.edges (keep_sub _ _ _),
        p.rooted,?_,p.boundary,?_⟩
      · intro R' hrk hrr F hF hroot
        have hs' : Disjoint S R' := by
          refine disjoint_left.mpr fun v hvs hvr => ?_
          exact (mem_sdiff.mp (p.sub (hrk hvr))).2 hvs
        have hcard : (F ∩ g.cut S).card ≤ 1 :=
          (card_le_card (inter_subset_inter hF (Subset.refl _))).trans hone
        obtain ⟨B',hb,hb',hroot'⟩ :=
          p.restr _ hrk hrr _ (keep_mono _ _ hF) (hroot.erase hs' hcard)
        exact ⟨B',Subset.trans hb (keep_sub _ _ _),hb',hroot'⟩
      · intro v hv hn
        by_cases hvs : v ∈ S
        · exact ⟨S,hs,hr,hvs,disjoint_left.mpr fun u hu hk => (mem_sdiff.mp (p.sub hk)).2 hu⟩
        · exact p.removed v (mem_sdiff.mpr ⟨hv,hvs⟩) hn

end PCTSP.RuntimeRootPrune
