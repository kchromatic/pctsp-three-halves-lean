module

public import PCTSP.Closure
public import PCTSP.Lift
public import PCTSP.Recover
public import PCTSP.EJIntegral

@[expose] public section

/-!
# The protected tree

Reverse deletion keeps every global cut crossed and every required
interior freely connected. A retained edge need only have a *local*
fundamental cut, possibly crossed by other edges leaving the region.
Maximality among regions with a missing global witness makes all such
other edges global bridges. Toggling their fundamental cuts gives the
missing witness.
-/

namespace PCTSP.Recovery
open Finset Model
open scoped symmDiff

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Every cut inside each prescribed region has a free witness in D. -/
def Inside (g : Graph V E) (U : Finset (Finset V)) (l : E → ℚ) (D : Finset E) : Prop :=
  ∀ C ∈ U, ∀ S ⊂ C, S.Nonempty →
    ∃ e ∈ D ∩ g.cut S, g.a e ∈ C ∧ g.b e ∈ C ∧ l e = 0

def Spans [Fintype V] (g : Graph V E) (D : Finset E) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ univ → (D ∩ g.cut S).Nonempty

variable {g : Graph V E} {D H : Finset E} {e : E}
  {U : Finset (Finset V)} {l : E → ℚ}

private def Bridge (g : Graph V E) (D : Finset E) (e : E) : Prop :=
  ∃ A, D ∩ g.cut A = {e}

/-- A cut with exactly one unclassified edge supplies that edge's own
fundamental cut. -/
private theorem isolate {S : Finset V}
    (he : e ∈ D ∩ g.cut S)
    (hrest : ∀ f ∈ D ∩ g.cut S, f ≠ e → Bridge g D f) :
    Bridge g D e := by
  suffices ∀ X : Finset E, ∀ A : Finset V, D ∩ g.cut A = X → e ∈ X →
      (∀ f ∈ X, f ≠ e → Bridge g D f) → Bridge g D e from
    this _ S rfl he hrest
  intro X
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro A hA he' hbridges
    by_cases h : ∀ f ∈ X, f = e
    · exact ⟨A,hA.trans (Subset.antisymm
        (fun f hf => mem_singleton.mpr (h f hf)) (singleton_subset_iff.mpr he'))⟩
    push_neg at h
    obtain ⟨f,hf,hne⟩ := h
    obtain ⟨B,hB⟩ := hbridges f hf hne
    refine ih (X.erase f) (erase_ssubset hf) (A ∆ B) ?_
      (mem_erase.mpr ⟨hne.symm,he'⟩) (fun d hd => hbridges d (mem_of_mem_erase hd))
    rw [← hA]
    have hfa : f ∈ g.cut A := (mem_inter.mp (hA.symm ▸ hf)).2
    ext x
    rw [mem_inter,EJ.cut_xor,mem_erase,mem_inter]
    by_cases hx : x ∈ D
    · have hxb : x ∈ g.cut B ↔ x = f := by simpa [hx] using Finset.ext_iff.mp hB x
      by_cases hxf : x = f
      · subst x
        simp [hxb,hfa]
      · simp [hx,hxb,hxf]
    · simp [hx]

variable [Fintype V]

private theorem global_bridge (h : Spans g D) (hn : ¬Spans g (D.erase e)) :
    Bridge g D e := by
  unfold Spans at hn
  push_neg at hn
  obtain ⟨S,hs,hne,hn'⟩ := hn
  obtain ⟨f,hf⟩ := h S hs hne
  have he (d : E) (hd : d ∈ D ∩ g.cut S) : d = e := by
    by_contra h'
    have hd' := mem_inter.mpr ⟨mem_erase.mpr ⟨h',(mem_inter.mp hd).1⟩,(mem_inter.mp hd).2⟩
    rw [hn'] at hd'
    simpa using hd'
  exact ⟨S, Subset.antisymm (fun d hd => mem_singleton.mpr (he d hd))
    (singleton_subset_iff.mpr ((he f hf) ▸ hf))⟩

private def Local (g : Graph V E) (l : E → ℚ) (D : Finset E) (e : E)
    (C : Finset V) : Prop :=
  g.a e ∈ C ∧ g.b e ∈ C ∧ l e = 0 ∧
  ∃ S ⊆ C, e ∈ D ∩ g.cut S ∧
    ∀ f ∈ D ∩ g.cut S, g.a f ∈ C → g.b f ∈ C → l f = 0 → f = e

omit [Fintype V] in
private theorem local_bridge (h : Inside g U l D) (hn : ¬Inside g U l (D.erase e)) :
    ∃ C ∈ U, Local g l D e C := by
  unfold Inside at hn
  push_neg at hn
  obtain ⟨C,hc,S,hs,hne,hn'⟩ := hn
  obtain ⟨f,hf,ha,hb,h0⟩ := h C hc S hs hne
  have only (d : E) (hd : d ∈ D ∩ g.cut S) (hda : g.a d ∈ C)
      (hdb : g.b d ∈ C) (hd0 : l d = 0) : d = e := by
    by_contra h'
    exact hn' d (mem_inter.mpr ⟨mem_erase.mpr ⟨h',(mem_inter.mp hd).1⟩,
      (mem_inter.mp hd).2⟩) hda hdb hd0
  obtain rfl := only f hf ha hb h0
  exact ⟨C,hc,ha,hb,h0,S,hs.1,hf,only⟩

private theorem all_bridges (hlam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hs : Spans g D) (hi : Inside g U l D)
    (hmin : ∀ e ∈ D, Spans g (D.erase e) → Inside g U l (D.erase e) → False) :
    ∀ e ∈ D, Bridge g D e := by
  classical
  have witness (e : E) (he : e ∈ D) (hn : ¬Bridge g D e) : ∃ C ∈ U, Local g l D e C := by
    by_cases hh : Spans g (D.erase e)
    · exact local_bridge hi (hmin e he hh)
    exact (hn (global_bridge hs hh)).elim
  by_contra! h
  obtain ⟨f,hf,hbad⟩ := h
  obtain ⟨B,hB,hfb⟩ := witness f hf hbad
  let L := U.filter fun C => ∃ e, ¬Bridge g D e ∧ Local g l D e C
  have hb : B ∈ L := mem_filter.mpr ⟨hB,f,hbad,hfb⟩
  obtain ⟨C,hC,hmax⟩ := L.exists_max_image card ⟨B,hb⟩
  obtain ⟨hc,e,he,_,_,_,S,hs',hes,honly⟩ := mem_filter.mp hC
  refine he (isolate hes ?_)
  intro d hd hne
  by_contra hnd
  obtain ⟨A,ha,hda⟩ := witness d (mem_inter.mp hd).1 hnd
  have hle := hmax A (mem_filter.mpr ⟨ha,d,hnd,hda⟩)
  obtain ⟨had,hbd,h0,_⟩ := hda
  have hac : A ⊆ C := by
    rcases hlam A ha C hc with h | h | h
    · exact h
    · rw [eq_of_subset_of_card_le h hle]
    · rcases Contraction.mem_cut.mp (mem_inter.mp hd).2 with hh | hh
      · exact (disjoint_left.mp h had (hs' hh.1)).elim
      · exact (disjoint_left.mp h hbd (hs' hh.1)).elim
  exact hne (honly d hd (hac had) (hac hbd) h0)

/-- Existence of a protected spanning tree, with a fundamental-cut
certificate for every one of its edge labels. -/
theorem protected_tree (hconn : Connected g)
    (hlam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hfree : Contraction.FreeInterior g U l) :
    ∃ D p, Fundamental g D p ∧ Spans g D ∧ Inside g U l D := by
  classical
  let L := (univ : Finset E).powerset.filter fun D => Spans g D ∧ Inside g U l D
  have hs : Spans g univ := fun S hs hne => by simpa using hconn S hs hne
  have hi : Inside g U l univ := by simpa [Inside,Contraction.FreeInterior] using hfree
  obtain ⟨D,hD,hmin⟩ := L.exists_min_image card
    ⟨univ,mem_filter.mpr ⟨mem_powerset_self _,hs,hi⟩⟩
  obtain ⟨_,hs',hi'⟩ := mem_filter.mp hD
  have h := all_bridges hlam hs' hi' (fun e he h1 h2 =>
    not_lt_of_ge (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h1,h2⟩))
      (card_erase_lt_of_mem he))
  have p (e : E) : ∃ S, e ∈ D → D ∩ g.cut S = {e} := by
    by_cases he : e ∈ D
    · obtain ⟨S,hS⟩ := h e he
      exact ⟨S,fun _ => hS⟩
    · exact ⟨∅,fun he' => (he he').elim⟩
  choose p hp using p
  exact ⟨D,p,hp,hs',hi'⟩

end PCTSP.Recovery

