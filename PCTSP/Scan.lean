module

public import PCTSP.Prune
public import PCTSP.History

@[expose] public section

/-!
The forward scan via an induction on the history. When only one side of a
merger has marks, the receiving endpoint on the unmarked side serves as a
temporary root. After the two recursive scans, we add the merging edge
entering that endpoint. If both sides have marks, no edge is added.
-/
namespace PCTSP.Scan
open Finset First
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {W R S X K A B Q : Finset V} {D F L H : Finset E}
    {fam ls rs : Finset (Finset V)} {a b head : E → V}

/-- One entering edge, independent of any multiplicity convention. -/
def Enters (g : Graph V E) (F : Finset E) (head : E → V) (S : Finset V) (e : E) : Prop :=
  e ∈ F ∧ e ∈ g.cut S ∧ head e ∈ S

structure Guard (g : Graph V E) (fam : Finset (Finset V)) (R : Finset V)
    (F : Finset E) (head : E → V) : Prop where
  ends : ∀ e ∈ F, head e = g.a e ∨ head e = g.b e
  unique : ∀ S ∈ fam, ∀ e f, Enters g F head S e → Enters g F head S f → e = f
  clear : ∀ S ∈ fam, ∀ e, Enters g F head S e → Disjoint S R

namespace Guard
variable (h : Guard g fam R F head)
include h

theorem one (S : Finset V) (hs : S ∈ fam) : enter g F head S ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨hl,ha⟩ := mem_filter.mp he
  obtain ⟨hr,hb⟩ := mem_filter.mp hf
  exact h.unique S hs e f ⟨(mem_inter.mp hl).1,(mem_inter.mp hl).2,ha⟩
    ⟨(mem_inter.mp hr).1,(mem_inter.mp hr).2,hb⟩

theorem zero (S : Finset V) (hs : S ∈ fam) (hn : ¬ Disjoint S R) : enter g F head S = 0 := by
  apply card_eq_zero.mpr
  ext e
  refine ⟨fun he => False.elim ?_, by simp⟩
  obtain ⟨hl,ha⟩ := mem_filter.mp he
  exact hn (h.clear S hs e ⟨(mem_inter.mp hl).1,(mem_inter.mp hl).2,ha⟩)

omit [DecidableEq E] in
theorem sub (hf : L ⊆ F) : Guard g fam R L head where
  ends := fun e he => h.ends e (hf he)
  unique := fun S hs e f he hg => h.unique S hs e f ⟨hf he.1,he.2⟩ ⟨hf hg.1,hg.2⟩
  clear := fun S hs e he => h.clear S hs e ⟨hf he.1,he.2⟩

omit [DecidableEq E] in
theorem addTop (ht : ∀ e ∈ F, g.a e ∈ W ∧ g.b e ∈ W) :
    Guard g (insert W fam) R F head := by
  have none (e) (he : Enters g F head W e) : False := by
    obtain ⟨ha,hb⟩ := ht e he.1
    rcases (mem_filter.mp he.2.1).2 with ⟨_,hn⟩|⟨_,hn⟩
    · exact hn hb
    · exact hn ha
  refine ⟨h.ends,?_,?_⟩
  · intro S hs e f he hf
    rcases mem_insert.mp hs with rfl|hs
    · exact (none _ he).elim
    · exact h.unique _ hs e f he hf
  · intro S hs e he
    rcases mem_insert.mp hs with rfl|hs
    · exact (none _ he).elim
    · exact h.clear _ hs e he

omit [DecidableEq E] in
theorem marks_add (x : V) (outside : ∀ S ∈ fam, x ∉ S) :
    Guard g fam (insert x R) F head := by
  refine ⟨h.ends,h.unique,?_⟩
  intro S hs e he
  refine disjoint_left.mpr fun v hv hm => ?_
  rcases mem_insert.mp hm with rfl|hvr
  · exact outside S hs hv
  · exact disjoint_left.mp (h.clear S hs e he) hv hvr

end Guard

structure Result (g : Graph V E) (fam : Finset (Finset V)) (W R : Finset V)
    (F : Finset E) (head : E → V) : Prop where
  rooted : Rooted g W R F
  guard : Guard g fam R F head

namespace Result

private theorem enters_side (_l : Result g ls A R L a) (r : Result g rs B R H b)
    (d : Disjoint X B) (hl : ∀ e ∈ L, head e = a e)
    (hr : ∀ e ∈ H, head e = b e) {e : E}
    (he : Enters g (L ∪ H) head X e) : Enters g L a X e := by
  rcases mem_union.mp he.1 with h|h
  · exact ⟨h,he.2.1,hl e h ▸ he.2.2⟩
  · have hh : head e ∈ B := by
      rw [hr e h]
      rcases r.guard.ends e h with ha|hb
      · rw [ha]; exact (r.rooted.supp e h).1
      · rw [hb]; exact (r.rooted.supp e h).2
    exact (disjoint_left.mp d he.2.2 hh).elim

/-- Compose two scans on disjoint ground sets, using the original heads
on each side. The ground sets may exceed the currently surviving vertices. -/
theorem pair {U T : Finset V} (l : Result g ls A R L a) (r : Result g rs B R H b)
    (d : Disjoint U T) (al : A ⊆ U) (br : B ⊆ T)
    (sl : ∀ S ∈ ls, S ⊆ U) (sr : ∀ S ∈ rs, S ⊆ T) :
    ∃ head, Result g (ls ∪ rs) (A ∪ B) R (L ∪ H) head := by
  let head := fun e => if e ∈ L then a e else b e
  have hl (e) (he : e ∈ L) : head e = a e := ite_eq_left he
  have hr (e) (he : e ∈ H) : head e = b e := by
    apply ite_eq_right
    intro he'
    exact disjoint_left.mp d (al (l.rooted.supp e he').1) (br (r.rooted.supp e he).1)
  have left (S) (hs : S ∈ ls) (e) (he : Enters g (L ∪ H) head S e) : Enters g L a S e :=
    enters_side l r (Disjoint.mono (sl S hs) br d) hl hr he
  have right (S) (hs : S ∈ rs) (e) (he : Enters g (L ∪ H) head S e) : Enters g H b S e := by
    rw [union_comm] at he
    exact enters_side r l (Disjoint.mono (sr S hs) al d.symm) hr hl he
  refine ⟨head,⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro e he
    rcases mem_union.mp he with he|he
    · exact ⟨mem_union_left _ (l.rooted.supp e he).1,mem_union_left _ (l.rooted.supp e he).2⟩
    · exact ⟨mem_union_right _ (r.rooted.supp e he).1,mem_union_right _ (r.rooted.supp e he).2⟩
  · intro X dx v hv hx
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨e,he,hc⟩ := l.rooted.cut X dx v hv hx
      exact ⟨e,mem_union_left _ he,hc⟩
    · obtain ⟨e,he,hc⟩ := r.rooted.cut X dx v hv hx
      exact ⟨e,mem_union_right _ he,hc⟩
  · intro e he
    rcases mem_union.mp he with he|he
    · rw [hl _ he]; exact l.guard.ends e he
    · rw [hr _ he]; exact r.guard.ends e he
  · intro S hs e f he hf
    rcases mem_union.mp hs with hs|hs
    · exact l.guard.unique S hs e f (left S hs e he) (left S hs f hf)
    · exact r.guard.unique S hs e f (right S hs e he) (right S hs f hf)
  · intro S hs e he
    rcases mem_union.mp hs with hs|hs
    · exact l.guard.clear S hs e (left S hs e he)
    · exact r.guard.clear S hs e (right S hs e he)


/-- Replace a temporary mark x by an incoming arc from the marked side. -/
theorem attach (p : Result g ls A (insert x R) L a) (q : Result g rs B R H b)
    (d : Disjoint A B) (unmarked : Disjoint A R)
    (sl : ∀ S ∈ ls, S ⊆ A) (sr : ∀ S ∈ rs, S ⊆ B)
    (e : E) (xa : x ∈ A) (yb : y ∈ B)
    (hxy : (g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y)) :
    ∃ head, Result g (insert (A ∪ B) (ls ∪ rs)) (A ∪ B) R (insert e (L ∪ H)) head := by
  have nx := disjoint_left.mp d xa
  have noq (S : Finset V) (hs : S ∈ rs) : x ∉ S := fun hi => nx (sr S hs hi)
  have q' : Result g rs B (insert x R) H b := by
    refine ⟨⟨q.rooted.supp,?_⟩, q.guard.marks_add _ noq⟩
    exact fun X dx => q.rooted.cut X (dx.mono_right (subset_insert _ _))
  obtain ⟨u,pu⟩ := pair p q' d (Subset.refl _) (Subset.refl _) sl sr
  let head := fun f => if f = e then x else u f
  have hx : head e = x := ite_eq_left rfl
  have supp : ∀ f ∈ insert e (L ∪ H), g.a f ∈ A ∪ B ∧ g.b f ∈ A ∪ B := by
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · rcases hxy with ⟨ha,hb⟩|⟨hb,ha⟩
      · rw [ha,hb]; exact ⟨mem_union_left _ xa, mem_union_right _ yb⟩
      · rw [ha,hb]; exact ⟨mem_union_right _ yb, mem_union_left _ xa⟩
    · exact pu.rooted.supp _ hf
  have old {S f} (hf : Enters g (insert e (L ∪ H)) head S f) (hn : f ≠ e) :
      Enters g (L ∪ H) u S f := by
    have hu : head f = u f := ite_eq_right hn
    exact ⟨(mem_insert.mp hf.1).resolve_left hn,hf.2.1,hu ▸ hf.2.2⟩
  have forced (S) (hs : S ∈ ls ∪ rs) (hi : x ∈ S)
      (f) (hf : Enters g (insert e (L ∪ H)) head S f) : f = e := by
    by_contra hn
    exact disjoint_left.mp (pu.guard.clear _ hs _ (old hf hn)) hi (mem_insert_self _ _)
  refine ⟨head,⟨supp,?_⟩,Guard.addTop ?_ supp⟩
  · intro X dx v hv hi
    by_cases hxi : x ∈ X
    · by_cases hyi : y ∈ X
      · obtain ⟨f,hf,hc⟩ := q.rooted.cut X dx y yb hyi
        exact ⟨f,mem_insert_of_mem (mem_union_right _ hf),hc⟩
      · refine ⟨e,mem_insert_self _ _,?_⟩
        rcases hxy with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [Graph.cut,ha,hb,hxi,hyi]
    · have dd : Disjoint X (insert x R) := by
        refine disjoint_left.mpr fun w hw hm => ?_
        rcases mem_insert.mp hm with rfl|hm
        · exact hxi hw
        · exact disjoint_left.mp dx hw hm
      obtain ⟨f,hf,hc⟩ := pu.rooted.cut _ dd v hv hi
      exact ⟨f,mem_insert_of_mem hf,hc⟩
  · constructor
    · intro f hf
      by_cases hn : f = e
      · subst f
        rw [hx]
        exact hxy.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
      · have hu : head f = u f := ite_eq_right hn
        rw [hu]
        exact pu.guard.ends _ ((mem_insert.mp hf).resolve_left hn)
    · intro S hs f j hf hj
      by_cases hi : x ∈ S
      · exact (forced _ hs hi _ hf).trans (forced _ hs hi _ hj).symm
      · have nf : f ≠ e := by
          intro hfe
          subst f
          exact hi (hx ▸ hf.2.2)
        have nj : j ≠ e := by
          intro hje
          subst j
          exact hi (hx ▸ hj.2.2)
        exact pu.guard.unique _ hs _ _ (old hf nf) (old hj nj)
    · intro S hs f hf
      by_cases hn : f = e
      · subst f
        have hi : x ∈ S := hx ▸ hf.2.2
        rcases mem_union.mp hs with hl|hr
        · exact unmarked.mono_left (sl _ hl)
        · exact (noq S hr hi).elim
      · exact (pu.guard.clear _ hs _ (old hf hn)).mono_right (subset_insert _ _)

end Result


/-- If a marked growth component contains a unique mark, every merger is
kept. Otherwise we still remember the inclusion of selected edges. -/
def Selected (g : Graph V E) (fam : Finset (Finset V)) (W R : Finset V) (D : Finset E) : Prop :=
  ∃ F ⊆ D, ∃ head, Result g fam W R F head ∧ ((W ∩ R).card ≤ 1 → F = D)

private theorem add_side {DA DB : Finset E} {x y : V}
    (l : ∀ R, Q ⊆ R → ¬ Disjoint A R → Selected g ls A R DA)
    (r : ∀ R, Q ⊆ R → ¬ Disjoint B R → Selected g rs B R DB)
    (sl : ∀ S ∈ ls, S ⊆ A) (sr : ∀ S ∈ rs, S ⊆ B)
    (d : Disjoint A B) (e : E) (hx : x ∈ A) (hy : y ∈ B)
    (he : (g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y))
    (hQ : Q ⊆ R) (ha : Disjoint A R) (hb : ¬ Disjoint B R) :
    Selected g (insert (A ∪ B) (ls ∪ rs)) (A ∪ B) R (insert e (DA ∪ DB)) := by
  obtain ⟨L,hl,a,p,fullL⟩ :=
    l (insert x R) (Subset.trans hQ (subset_insert _ _))
      (fun hh => disjoint_left.mp hh hx (mem_insert_self _ _))
  obtain ⟨H,hr,b,q,fullH⟩ := r R hQ hb
  obtain ⟨head,h⟩ := Result.attach p q d ha sl sr e hx hy he
  refine ⟨insert e (L ∪ H), insert_subset_insert _ (union_subset_union hl hr),head,h,?_⟩
  intro hone
  have sm : A ∩ insert x R ⊆ {x} := by
    intro w hw
    obtain ⟨hwa,hwr⟩ := mem_inter.mp hw
    exact mem_singleton.mpr ((mem_insert.mp hwr).resolve_right (disjoint_left.mp ha hwa))
  have lm : (A ∩ insert x R).card ≤ 1 := (card_le_card sm).trans (by simp)
  have rm : (B ∩ R).card ≤ 1 :=
    (card_le_card (inter_subset_inter subset_union_right (Subset.refl _))).trans hone
  rw [fullL lm,fullH rm]

theorem History.scan (p : History g Q W D fam) :
    ∀ R, Q ⊆ R → ¬ Disjoint W R → Selected g fam W R D := by
  induction p with
  | start W h =>
    intro R hQ hn
    have hr : W ⊆ R := by
      rcases h with h|h
      · exact Subset.trans h hQ
      · obtain ⟨x,hx,hxr⟩ := not_disjoint_iff.mp hn
        intro y hy
        rw [card_le_one.mp h y hy x hx]
        exact hxr
    refine ⟨∅, Subset.refl _, g.a,⟨⟨by simp,?_⟩,⟨by simp,?_,?_⟩⟩, fun _ => rfl⟩
    · exact fun _ dx _ hv hx => False.elim (disjoint_left.mp dx hx (hr hv))
    · intro S hs e f he; simp [Enters] at he
    · intro S hs e he; simp [Enters] at he
  | @merge A B DA DB ls rs p q d e cross ih jh =>
    intro R hQ hm
    have xy : ∃ x ∈ A, ∃ y ∈ B,
        (g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y) := by
      rcases cross with ⟨ha,hb⟩|⟨hb,ha⟩
      · exact ⟨_,ha,_,hb,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨_,hb,_,ha,Or.inr ⟨rfl,rfl⟩⟩
    obtain ⟨x,hx,y,hy,he⟩ := xy
    by_cases ha : Disjoint A R
    · have hb : ¬ Disjoint B R := fun h => hm (disjoint_union_left.mpr ⟨ha,h⟩)
      exact add_side ih jh p.sub q.sub d e hx hy he hQ ha hb
    by_cases hb : Disjoint B R
    · rw [union_comm A B, union_comm ls rs, union_comm DA DB]
      exact add_side jh ih q.sub p.sub d.symm e hy hx
        (he.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)) hQ hb ha
    obtain ⟨L,hl,a,hp,_⟩ := ih R hQ ha
    obtain ⟨H,hr,b,hq,_⟩ := jh R hQ hb
    obtain ⟨u,hu⟩ := Result.pair hp hq d (Subset.refl _) (Subset.refl _) p.sub q.sub
    refine ⟨L ∪ H, Subset.trans (union_subset_union hl hr) (subset_insert _ _), u,
      ⟨hu.rooted,hu.guard.addTop hu.rooted.supp⟩,?_⟩
    intro hone
    obtain ⟨v,hv,hvr⟩ := not_disjoint_iff.mp ha
    obtain ⟨w,hw,hwr⟩ := not_disjoint_iff.mp hb
    have h := card_le_one.mp hone v (mem_inter.mpr ⟨mem_union_left _ hv,hvr⟩)
      w (mem_inter.mpr ⟨mem_union_right _ hw,hwr⟩)
    exact (disjoint_left.mp d hv (h.symm ▸ hw)).elim

end PCTSP.Scan
