module

public import PCTSP.FirstTrace

@[expose] public section

/-!
Repeated deletion of a set hanging from one edge (§3.2). We use a cut
invariant rather than uniqueness of paths. It works simultaneously for the
first scan and *every* rescan with additional surviving marks. In particular
the restriction in §4 is justified without a separate forest path lemma.
-/
namespace PCTSP.Scan
open Finset First
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {W R S X K : Finset V} {D F B : Finset E}

structure Rooted (g : Graph V E) (W R : Finset V) (D : Finset E) : Prop where
  supp : ∀ e ∈ D, g.a e ∈ W ∧ g.b e ∈ W
  cut : ∀ X : Finset V, Disjoint X R → ∀ v ∈ W, v ∈ X → ∃ e ∈ D, e ∈ g.cut X

namespace Rooted
variable (h : Rooted g W R D)
include h

omit [DecidableEq E] in
theorem reach (v : V) (hv : v ∈ W) : ∃ w ∈ R, Reach g D v w := by
  classical
  by_contra hn
  let X := W.filter (fun u => ¬ ∃ w ∈ R, Reach g D u w)
  have noMark : Disjoint X R := by
    refine disjoint_left.mpr fun w hw hr => ?_
    exact (mem_filter.mp hw).2 ⟨w, hr, Reach.refl w⟩
  obtain ⟨e,he,hcross⟩ := h.cut X noMark v hv (mem_filter.mpr ⟨hv,hn⟩)
  have fromOutside (u : V) (hu : u ∈ W) (hn : u ∉ X) : ∃ w ∈ R, Reach g D u w := by
    by_contra hno
    exact hn (mem_filter.mpr ⟨hu,hno⟩)
  rcases (mem_filter.mp hcross).2 with ⟨ha,hb⟩|⟨hb,ha⟩
  · obtain ⟨w,hw,path⟩ := fromOutside _ (h.supp e he).2 hb
    exact (mem_filter.mp ha).2 ⟨w,hw,Reach.step he (.inl ⟨rfl,rfl⟩) path⟩
  · obtain ⟨w,hw,path⟩ := fromOutside _ (h.supp e he).1 ha
    exact (mem_filter.mp hb).2 ⟨w,hw,Reach.step he (.inr ⟨rfl,rfl⟩) path⟩

end Rooted

def keep (g : Graph V E) (D : Finset E) (S : Finset V) : Finset E :=
  D.filter fun e => g.a e ∉ S ∧ g.b e ∉ S

omit [Fintype E] [DecidableEq E] in
theorem keep_mono (g : Graph V E) (S : Finset V) (h : F ⊆ D) :
    keep g F S ⊆ keep g D S := filter_subset_filter _ h

omit [Fintype E] [DecidableEq E] in
theorem keep_sub (g : Graph V E) (D : Finset E) (S : Finset V) :
    keep g D S ⊆ D := filter_subset _ _

omit [DecidableEq E] in
private theorem separate {e : E}
    (hc : e ∈ g.cut (X \ S) ∨ e ∈ g.cut ((X \ S) ∪ S))
    (h : e ∉ g.cut S) : (g.a e ∉ S ∧ g.b e ∉ S) ∧ e ∈ g.cut X := by
  simp only [Graph.cut, mem_filter, mem_univ, true_and, mem_union, mem_sdiff] at hc h ⊢
  by_cases ha : g.a e ∈ S <;> by_cases hb : g.b e ∈ S <;> simp_all

omit [DecidableEq E] in
private theorem triple {e : E} (h : e ∈ g.cut S)
    (h1 : e ∈ g.cut (X \ S)) (h2 : e ∈ g.cut ((X \ S) ∪ S)) : False := by
  simp only [Graph.cut, mem_filter, mem_univ, true_and, mem_union, mem_sdiff] at h h1 h2
  by_cases ha : g.a e ∈ S <;> by_cases hb : g.b e ∈ S <;> simp_all

/-- An unmarked pendant set may be removed from any rooted subforest.
The two tests of connectivity differ in which shore contains S. -/
theorem Rooted.erase (h : Rooted g W R D) (hs : Disjoint S R)
    (hone : (D ∩ g.cut S).card ≤ 1) : Rooted g (W \ S) R (keep g D S) := by
  constructor
  · intro e he
    obtain ⟨hd,ha,hb⟩ := mem_filter.mp he
    exact ⟨mem_sdiff.mpr ⟨(h.supp e hd).1,ha⟩, mem_sdiff.mpr ⟨(h.supp e hd).2,hb⟩⟩
  intro X hx v hv hvx
  obtain ⟨hw,hns⟩ := mem_sdiff.mp hv
  have hx' : Disjoint (X \ S) R := Disjoint.mono_left sdiff_subset hx
  have hv' : v ∈ X \ S := mem_sdiff.mpr ⟨hvx,hns⟩
  obtain ⟨e,he,hce⟩ := h.cut _ hx' v hw hv'
  by_cases ec : e ∈ g.cut S
  · obtain ⟨f,hf,hcf⟩ := h.cut _ (disjoint_union_left.mpr ⟨hx',hs⟩) v hw (mem_union_left _ hv')
    have fc : f ∉ g.cut S := by
      intro hc
      have eq := card_le_one.mp hone f (mem_inter.mpr ⟨hf,hc⟩) e (mem_inter.mpr ⟨he,ec⟩)
      subst f
      exact triple ec hce hcf
    obtain ⟨hkeep,hcut⟩ := separate (X := X) (Or.inr hcf) fc
    exact ⟨f,mem_filter.mpr ⟨hf,hkeep⟩,hcut⟩
  · obtain ⟨hkeep,hcut⟩ := separate (X := X) (Or.inl hce) ec
    exact ⟨e,mem_filter.mpr ⟨he,hkeep⟩,hcut⟩

/-- Simultaneous restriction to the survivors K, preserving connectivity
for any rescan with a larger set of marks retained in K. -/
def Restricts (g : Graph V E) (W R K : Finset V) (D B : Finset E) : Prop :=
  ∀ R' : Finset V, R' ⊆ K → R ⊆ R' → ∀ F ⊆ D, Rooted g W R' F →
    ∃ B' ⊆ F, B' ⊆ B ∧ Rooted g K R' B'

structure Pruned (g : Graph V E) (W R : Finset V) (D : Finset E)
    (frozen : Finset V → Prop) (K : Finset V) (B : Finset E) : Prop where
  marks : R ⊆ K
  sub : K ⊆ W
  edges : B ⊆ D
  rooted : Rooted g K R B
  restr : Restricts g W R K D B
  boundary : ∀ S, frozen S → Disjoint S R → ¬ Disjoint S K → 2 ≤ (B ∩ g.cut S).card
  removed : ∀ v ∈ W, v ∉ K → ∃ S, frozen S ∧ Disjoint S R ∧ v ∈ S ∧ Disjoint S K

theorem prune {W : Finset V} {D : Finset E}
    (frozen : Finset V → Prop) (hR : R ⊆ W) (h : Rooted g W R D) :
    ∃ K B, Pruned g W R D frozen K B := by
  classical
  by_cases done : ∀ S, frozen S → Disjoint S R → ¬ Disjoint S W → 2 ≤ (D ∩ g.cut S).card
  · exact ⟨W,D, hR, Subset.refl _, Subset.refl _, h,
      fun _ _ _ F hF hroot => ⟨F,Subset.refl _,hF,hroot⟩,done,
      fun _ hv hn => False.elim (hn hv)⟩
  push_neg at done
  obtain ⟨S,hs,hr,hw,hone⟩ := done
  have hR' : R ⊆ W \ S := fun v hv =>
    mem_sdiff.mpr ⟨hR hv,fun hm => disjoint_left.mp hr hm hv⟩
  have smaller : (W \ S).card < W.card := by
    obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp hw
    exact card_lt_card ⟨sdiff_subset, fun hsub => (mem_sdiff.mp (hsub hw)).2 hv⟩
  obtain ⟨K,B,p⟩ := prune frozen hR' (h.erase hr (by omega))
  refine ⟨K,B,p.marks,Subset.trans p.sub sdiff_subset, Subset.trans p.edges (keep_sub _ _ _),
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

end PCTSP.Scan
