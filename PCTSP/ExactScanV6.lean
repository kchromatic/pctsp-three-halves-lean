module

public import PCTSP.Scan
public import PCTSP.HistoryForestV6

@[expose] public section

/-! Direct edge-membership characterization of the Kruskal replay. -/
namespace PCTSP.Scan
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable {g : Graph V E} {Q R A B : Finset V} {DA DB : Finset E}
    {lf rf : Finset (Finset V)}

/-- True if an edge connects disjoint historical sets both meeting R. -/
def Blocked (g : Graph V E) (fam : Finset (Finset V)) (R : Finset V) (e : E) : Prop :=
  ∃ X ∈ fam, ∃ Y ∈ fam, Disjoint X Y ∧ ¬ Disjoint X R ∧ ¬ Disjoint Y R ∧
    g.a e ∈ X ∧ g.b e ∈ Y

variable (p : History g Q A DA lf) (q : History g Q B DB rf) (dis : Disjoint A B)
include p q dis

private theorem child_left {X Y : Finset V} {v w : V}
    (hx : X ∈ insert (A ∪ B) (lf ∪ rf)) (hy : Y ∈ insert (A ∪ B) (lf ∪ rf))
    (hXY : Disjoint X Y) (hv : v ∈ X) (hw : w ∈ Y) (hva : v ∈ A) : X ∈ lf := by
  have sub (S : Finset V) (hs : S ∈ insert (A ∪ B) (lf ∪ rf)) : S ⊆ A ∪ B := by
    rcases mem_insert.mp hs with rfl | hs
    · exact Subset.refl _
    rcases mem_union.mp hs with hl | hr
    · exact Subset.trans (p.sub _ hl) subset_union_left
    · exact Subset.trans (q.sub _ hr) subset_union_right
  rcases mem_insert.mp hx with rfl | hx'
  · exact (disjoint_left.mp hXY (sub _ hy hw) hw).elim
  rcases mem_union.mp hx' with hl | hr
  · exact hl
  · exact (disjoint_left.mp dis hva (q.sub _ hr hv)).elim

private theorem child_right {X Y : Finset V} {v w : V}
    (hx : X ∈ insert (A ∪ B) (lf ∪ rf)) (hy : Y ∈ insert (A ∪ B) (lf ∪ rf))
    (hXY : Disjoint X Y) (hv : v ∈ X) (hw : w ∈ Y) (hvb : v ∈ B) : X ∈ rf := by
  have hx' : X ∈ insert (B ∪ A) (rf ∪ lf) := by simpa [union_comm] using hx
  have hy' : Y ∈ insert (B ∪ A) (rf ∪ lf) := by simpa [union_comm] using hy
  exact child_left q p dis.symm hx' hy' hXY hv hw hvb

/-- Blocking of an already recorded edge is unchanged by later mergers. -/
theorem blocked_child_left {e : E} (he : e ∈ DA) :
    Blocked g (insert (A ∪ B) (lf ∪ rf)) R e ↔ Blocked g lf R e := by
  constructor
  · rintro ⟨X,hX,Y,hY,hd,hx,hy,ha,hb⟩
    obtain ⟨hea,heb⟩ := p.ends e he
    exact ⟨X,child_left p q dis hX hY hd ha hb hea,Y,
      child_left p q dis hY hX hd.symm hb ha heb,hd,hx,hy,ha,hb⟩
  · rintro ⟨X,hX,Y,hY,hd,hx,hy,ha,hb⟩
    exact ⟨X,mem_insert_of_mem (mem_union_left _ hX),Y,mem_insert_of_mem (mem_union_left _ hY),hd,hx,hy,ha,hb⟩

theorem blocked_child_right {e : E} (he : e ∈ DB) :
    Blocked g (insert (A ∪ B) (lf ∪ rf)) R e ↔ Blocked g rf R e := by
  simpa [union_comm] using blocked_child_left (R := R) q p dis.symm he

/-- A new merger edge is blocked exactly when both premerge components
already meet the chosen roots. -/
theorem blocked_merge {e : E} (cross : (g.a e ∈ A ∧ g.b e ∈ B) ∨ (g.b e ∈ A ∧ g.a e ∈ B)) :
    Blocked g (insert (A ∪ B) (lf ∪ rf)) R e ↔ (¬ Disjoint A R ∧ ¬ Disjoint B R) := by
  constructor
  · rintro ⟨X,hX,Y,hY,hd,hx,hy,ha,hb⟩
    rcases cross with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have hxl := p.sub X (child_left p q dis hX hY hd ha hb h1)
      have hyr := q.sub Y (child_right p q dis hY hX hd.symm hb ha h2)
      exact ⟨fun h => hx (h.mono_left hxl),fun h => hy (h.mono_left hyr)⟩
    · have hyl := p.sub Y (child_left p q dis hY hX hd.symm hb ha h1)
      have hxr := q.sub X (child_right p q dis hX hY hd ha hb h2)
      exact ⟨fun h => hy (h.mono_left hyl),fun h => hx (h.mono_left hxr)⟩
  · intro ⟨h1,h2⟩
    have hp : A ∈ insert (A ∪ B) (lf ∪ rf) := mem_insert_of_mem (mem_union_left rf p.top)
    have hq : B ∈ insert (A ∪ B) (lf ∪ rf) := mem_insert_of_mem (mem_union_right lf q.top)
    rcases cross with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ⟨A,hp,B,hq,dis,h1,h2,ha,hb⟩
    · exact ⟨B,hq,A,hp,dis.symm,h2,h1,hb,ha⟩

omit q dis in
theorem not_blocked {e : E} (h : Disjoint A R) : ¬ Blocked g lf R e := by
  rintro ⟨X,hX,_,_,_,hn,_,_,_⟩
  exact hn (h.mono_left (p.sub _ hX))

omit q dis in
theorem not_blocked_temp {e : E} {v : V} (h : Disjoint A R) : ¬ Blocked g lf (insert v R) e := by
  rintro ⟨X,hX,Y,hY,hXY,hx,hy,_,_⟩
  obtain ⟨a,ha,har⟩ := not_disjoint_iff.mp hx
  obtain ⟨b,hb,hbr⟩ := not_disjoint_iff.mp hy
  have h1 := (mem_insert.mp har).resolve_right (fun hr => disjoint_left.mp h (p.sub _ hX ha) hr)
  have h2 := (mem_insert.mp hbr).resolve_right (fun hr => disjoint_left.mp h (p.sub _ hY hb) hr)
  subst a
  subst b
  exact disjoint_left.mp hXY ha hb

private theorem edge_disjoint : Disjoint DA DB := by
  exact disjoint_left.mpr fun e ha hb => disjoint_left.mp dis (p.ends e ha).1 (q.ends e hb).1

private theorem edge_new {e : E} (cross : (g.a e ∈ A ∧ g.b e ∈ B) ∨ (g.b e ∈ A ∧ g.a e ∈ B)) :
    e ∉ DA ∧ e ∉ DB := by
  rcases cross with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨fun h => disjoint_left.mp dis (p.ends e h).2 hb,fun h => disjoint_left.mp dis ha (q.ends e h).1⟩
  · exact ⟨fun h => disjoint_left.mp dis (p.ends e h).1 hb,fun h => disjoint_left.mp dis ha (q.ends e h).2⟩

variable [Fintype E]
def ExactSelected (g : Graph V E) (fam : Finset (Finset V)) (W R : Finset V) (D : Finset E) : Prop :=
  ∃ F ⊆ D, ∃ head, Result g fam W R F head ∧ (∀ e ∈ D, e ∈ F ↔ ¬ Blocked g fam R e)

/-- During a merge of a rootless side into a rooted side, every edge of
the rootless side is kept, including the new connecting edge. -/
private theorem exact_attach {x y : V}
    (l : ∀ R, Q ⊆ R → ¬ Disjoint A R → ExactSelected g lf A R DA)
    (r : ∀ R, Q ⊆ R → ¬ Disjoint B R → ExactSelected g rf B R DB)
    (e : E) (hx : x ∈ A) (hy : y ∈ B)
    (he : (g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y))
    (hQ : Q ⊆ R) (ha : Disjoint A R) (hb : ¬ Disjoint B R) :
    ExactSelected g (insert (A ∪ B) (lf ∪ rf)) (A ∪ B) R (insert e (DA ∪ DB)) := by
  obtain ⟨L,hl,u,lu,lex⟩ := l (insert x R) (Subset.trans hQ (subset_insert _ _))
    (fun h => disjoint_left.mp h hx (mem_insert_self _ _))
  obtain ⟨H,hh,v,hv,hex⟩ := r R hQ hb
  obtain ⟨head,res⟩ := Result.attach lu hv dis ha p.sub q.sub e hx hy he
  have cross : (g.a e ∈ A ∧ g.b e ∈ B) ∨ (g.b e ∈ A ∧ g.a e ∈ B) := by
    rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2,hx,hy]
  have full : L = DA := by
    apply Subset.antisymm hl
    exact fun f hf => (lex f hf).mpr (not_blocked_temp p ha)
  rw [full] at res
  refine ⟨insert e (DA ∪ H), insert_subset_insert _ (union_subset_union (Subset.refl _) hh),head,res,?_⟩
  intro f hf
  rcases mem_insert.mp hf with rfl | hf
  · simp [blocked_merge p q dis cross,ha]
  rcases mem_union.mp hf with hL | hR
  · simp [hL,blocked_child_left p q dis hL,not_blocked p ha]
  · have hn := edge_new p q dis cross
    have hne : f ≠ e := fun h => hn.2 (h ▸ hR)
    have hleft : f ∉ DA := fun h => disjoint_left.mp (edge_disjoint p q dis) h hR
    simp [hne,hleft,blocked_child_right p q dis hR,hex f hR]

omit p q dis in
/-- The scan produces exactly the unblocked edges. This strengthens the
older Scan.History.scan, whose invariant did not explicitly characterize
the selected edge set. -/
theorem History.scan_exact {W : Finset V} {D : Finset E} {fam : Finset (Finset V)}
    (history : History g Q W D fam) :
    ∀ R, Q ⊆ R → ¬ Disjoint W R → ExactSelected g fam W R D := by
  induction history with
  | start W h =>
    intro R hQ hn
    have hr : W ⊆ R := by
      rcases h with h | h
      · exact Subset.trans h hQ
      · obtain ⟨x,hx,hxr⟩ := not_disjoint_iff.mp hn
        intro y hy
        rw [card_le_one.mp h y hy x hx]
        exact hxr
    refine ⟨∅, Subset.refl _, g.a,⟨⟨by simp,?_⟩,⟨by simp,?_,?_⟩⟩,by simp⟩
    · exact fun _ dx _ hv hx => False.elim (disjoint_left.mp dx hx (hr hv))
    · intro S hs e f he; simp [Enters] at he
    · intro S hs e he; simp [Enters] at he
  | @merge A B DA DB ls rs p q dis e cross ih jh =>
    intro R hQ hm
    have xy : ∃ x ∈ A, ∃ y ∈ B,
        (g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y) := by
      rcases cross with ⟨ha,hb⟩|⟨hb,ha⟩
      · exact ⟨_,ha,_,hb,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨_,hb,_,ha,Or.inr ⟨rfl,rfl⟩⟩
    obtain ⟨x,hx,y,hy,he⟩ := xy
    by_cases ha : Disjoint A R
    · have hb : ¬ Disjoint B R := fun h => hm (disjoint_union_left.mpr ⟨ha,h⟩)
      exact exact_attach p q dis ih jh e hx hy he hQ ha hb
    by_cases hb : Disjoint B R
    · rw [union_comm A B, union_comm ls rs, union_comm DA DB]
      exact exact_attach q p dis.symm jh ih e hy hx
        (he.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)) hQ hb ha
    obtain ⟨L,hl,a,hp,lex⟩ := ih R hQ ha
    obtain ⟨H,hr,b,hq,hex⟩ := jh R hQ hb
    obtain ⟨u,hu⟩ := Result.pair hp hq dis (Subset.refl _) (Subset.refl _) p.sub q.sub
    refine ⟨L ∪ H, Subset.trans (union_subset_union hl hr) (subset_insert _ _), u,
      ⟨hu.rooted,hu.guard.addTop hu.rooted.supp⟩,?_⟩
    have hn := edge_new p q dis cross
    have hdis := edge_disjoint p q dis
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · simp [show f ∉ L from fun h => hn.1 (hl h), show f ∉ H from fun h => hn.2 (hr h),blocked_merge p q dis cross,ha,hb]
    rcases mem_union.mp hf with hL | hR
    · have hnot : f ∉ H := fun h => disjoint_left.mp hdis hL (hr h)
      simp [hnot,blocked_child_left p q dis hL,lex f hL]
    · have hnot : f ∉ L := fun h => disjoint_left.mp hdis (hl h) hR
      simp [hnot,blocked_child_right p q dis hR,hex f hR]

end PCTSP.Scan
