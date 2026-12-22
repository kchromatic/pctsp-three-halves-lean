module

public import PCTSP.Stages
public import PCTSP.Lift
public import PCTSP.Switch

@[expose] public section

namespace PCTSP
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] {g : Graph V E}
    {Q W : Finset V} {D : Finset E} {fam : Finset (Finset V)}

namespace Scan.History
variable (p : History g Q W D fam)
include p

theorem laminar : ∀ A ∈ fam, ∀ B ∈ fam, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  induction p with
  | start => simp
  | merge l r dis e cross ih jh =>
    have sub := (History.merge l r dis e cross).sub
    intro A ha B hb
    rcases mem_insert.mp ha with rfl|ha'
    · exact .inr (.inl (sub _ hb))
    rcases mem_insert.mp hb with rfl|hb'
    · exact .inl (sub _ ha)
    rcases mem_union.mp ha' with hl|hr <;> rcases mem_union.mp hb' with ml|mr
    · exact ih _ hl _ ml
    · exact .inr (.inr (dis.mono (l.sub _ hl) (r.sub _ mr)))
    · exact .inr (.inr (dis.symm.mono (r.sub _ hr) (l.sub _ ml)))
    · exact jh _ hr _ mr

theorem restrict {X : Finset V} (hx : X ∈ fam) :
    ∃ B ⊆ D, ∃ U, History g Q X B U := by
  induction p with
  | start C h =>
    obtain rfl := mem_singleton.mp hx
    exact ⟨_,Subset.refl _,_,.start _ h⟩
  | merge l r dis e cross ih jh =>
    rcases mem_insert.mp hx with rfl|h
    · exact ⟨_,Subset.refl _,_,.merge l r dis e cross⟩
    rcases mem_union.mp h with hl|hr
    · obtain ⟨B,hB,U,hU⟩ := ih hl
      exact ⟨B,fun _ hb => mem_insert_of_mem (mem_union_left _ (hB hb)),U,hU⟩
    · obtain ⟨B,hB,U,hU⟩ := jh hr
      exact ⟨B,fun _ hb => mem_insert_of_mem (mem_union_right _ (hB hb)),U,hU⟩

theorem uniform [Fintype E] {S : Finset V} (hd : Disjoint W Q)
    (h : ∀ e ∈ D, e ∉ g.cut S) (v : V) (hv : v ∈ W) (u : V) (hu : u ∈ W) :
    v ∈ S ↔ u ∈ S := by
  induction p generalizing v u with
  | start C hh =>
    rcases hh with h|h
    · exact (disjoint_left.mp hd hv (h hv)).elim
    · rw [card_le_one.mp h v hv u hu]
  | @merge A B lD rD fl fr l r dis e cross ih jh =>
    have il := ih (hd.mono_left subset_union_left)
      (fun i hi => h i (mem_insert_of_mem (mem_union_left _ hi)))
    have ir := jh (hd.mono_left subset_union_right)
      (fun i hi => h i (mem_insert_of_mem (mem_union_right _ hi)))
    have hh : g.a e ∈ S ↔ g.b e ∈ S := by
      have hh := h e (mem_insert_self _ _)
      simp only [Graph.cut,mem_filter,mem_univ,true_and] at hh
      exact ⟨fun a => by_contra fun b => hh (.inl ⟨a,b⟩),
        fun b => by_contra fun a => hh (.inr ⟨b,a⟩)⟩
    have lr : ∀ x ∈ A, ∀ y ∈ B, x ∈ S ↔ y ∈ S := by
      intro x hx y hy
      rcases cross with ⟨ha,hb⟩|⟨hb,ha⟩
      · exact (il _ hx _ ha).trans (hh.trans (ir _ hb _ hy))
      · exact (il _ hx _ hb).trans (hh.symm.trans (ir _ ha _ hy))
    rcases mem_union.mp hv with h1|h1 <;> rcases mem_union.mp hu with h2|h2
    · exact il _ h1 _ h2
    · exact lr _ h1 _ h2
    · exact (lr _ h2 _ h1).symm
    · exact ir _ h1 _ h2

end Scan.History

namespace Growth.Forest
variable (f : Forest g Q)
include f

theorem laminar : ∀ A ∈ f.fam, ∀ B ∈ f.fam, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  intro A ha B hb
  obtain ⟨C,hC,hA⟩ := mem_biUnion.mp ha
  obtain ⟨D,hD,hB⟩ := mem_biUnion.mp hb
  by_cases hh : C = D
  · subst D; exact (f.hist _ hC).laminar _ hA _ hB
  exact .inr (.inr ((f.disjoint hC hD hh).mono ((f.hist _ hC).sub _ hA)
    ((f.hist _ hD).sub _ hB)))

theorem free [Fintype E] {l : E → ℚ} {U : Finset (Finset V)}
    (hs : U ⊆ f.fam) (hq : ∀ A ∈ U, Disjoint A Q) (hl : ∀ e ∈ f.D, l e = 0) :
    Contraction.FreeInterior g U l := by
  intro A ha S hs' hn
  obtain ⟨C,hC,hA⟩ := mem_biUnion.mp (hs ha)
  obtain ⟨B,hB,L,hL⟩ := (f.hist _ hC).restrict hA
  by_contra hno
  have hc : ∀ e ∈ B, e ∉ g.cut S := by
    intro e he hm
    exact hno ⟨e,hm,(hL.ends _ he).1,(hL.ends _ he).2,hl e (mem_biUnion.mpr ⟨C,hC,hB he⟩)⟩
  obtain ⟨v,hv⟩ := hn
  exact hs'.2 (fun u hu => (hL.uniform (hq A ha) hc v (hs'.1 hv) u hu).mp hv)

end Growth.Forest
end PCTSP
