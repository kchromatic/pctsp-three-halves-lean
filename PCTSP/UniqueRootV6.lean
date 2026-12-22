module

public import PCTSP.ExactScanV6
public import PCTSP.Assembly

@[expose] public section

/-! A direct one-root-per-tree theorem for the exact unblocked forest,
using separating cuts. No arbitrary choice of orientation is needed. -/
namespace PCTSP.Scan
open Finset First
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {Q R W A B : Finset V} {D F DA DB : Finset E}
    {fam lf rf : Finset (Finset V)}

omit [DecidableEq E] in
private theorem cut_iff_not {S : Finset V} {e : E} :
    e ∉ g.cut S ↔ (g.a e ∈ S ↔ g.b e ∈ S) := by
  simp only [Graph.cut,mem_filter,mem_univ,true_and]
  by_cases ha : g.a e ∈ S <;> by_cases hb : g.b e ∈ S <;> simp [ha,hb]

/-- Separation by a cut containing one vertex and not the other, crossed
by none of the relevant edges. -/
def Separated (g : Graph V E) (F : Finset E) (x y : V) : Prop :=
  ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ ∀ e ∈ F, e ∉ g.cut S

omit [DecidableEq E] in
private theorem separated_forbidden {x y : V} (h : Separated g F x y) (p : Reach g F x y) : False := by
  obtain ⟨S,hx,hy,hS⟩ := h
  obtain ⟨e,he,hcross⟩ := Model.path_cut p S hx hy
  exact hS e he hcross

/-- Extend a child separating cut by all or none of the other child.
Including the opposite child iff the merger endpoint is in the cut
ensures the merger edge is never crossed. -/
private theorem extend_separation
    (p : History g Q A DA lf) (q : History g Q B DB rf) (dis : Disjoint A B)
    {e : E} {u v x y : V} (hu : u ∈ A) (hv : v ∈ B)
    (cross : (g.a e = u ∧ g.b e = v) ∨ (g.b e = u ∧ g.a e = v))
    (sub : F ⊆ insert e (DA ∪ DB)) (hx : x ∈ A) (hy : y ∈ A)
    (sep : Separated g (F ∩ DA) x y) : Separated g F x y := by
  obtain ⟨S,hxs,hys,hS⟩ := sep
  let C := (S ∩ A) ∪ (if u ∈ S then B else ∅)
  have left (a : V) (ha : a ∈ A) : a ∈ C ↔ a ∈ S := by
    have hb : a ∉ B := fun h => disjoint_left.mp dis ha h
    by_cases h : u ∈ S <;> simp [C,ha,hb,h]
  have right (b : V) (hb : b ∈ B) : b ∈ C ↔ u ∈ S := by
    have ha : b ∉ A := fun h => disjoint_left.mp dis h hb
    by_cases h : u ∈ S <;> simp [C,ha,hb,h]
  refine ⟨C,(left x hx).mpr hxs,fun h => hys ((left y hy).mp h),?_⟩
  intro f hf
  apply cut_iff_not.mpr
  rcases mem_insert.mp (sub hf) with rfl | hf'
  · have eq := (left u hu).trans (right v hv).symm
    rcases cross with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simpa [ha,hb] using eq
    · simpa [ha,hb] using eq.symm
  rcases mem_union.mp hf' with hl | hr
  · obtain ⟨ha,hb⟩ := p.ends f hl
    exact (left _ ha).trans ((cut_iff_not.mp (hS f (mem_inter.mpr ⟨hf,hl⟩))).trans (left _ hb).symm)
  · obtain ⟨ha,hb⟩ := q.ends f hr
    exact (right _ ha).trans (right _ hb).symm

/-- If the two historical children contain roots, the joining edge is
blocked. Thus the original shore of either child separates its roots from
the opposite side in every allowed subforest. -/
private theorem opposite_separation
    (p : History g Q A DA lf) (q : History g Q B DB rf) (dis : Disjoint A B)
    {e : E} {x y : V} (hx : x ∈ A) (hy : y ∈ B) (hxr : x ∈ R) (hyr : y ∈ R)
    (cross : (g.a e ∈ A ∧ g.b e ∈ B) ∨ (g.b e ∈ A ∧ g.a e ∈ B))
    (sub : F ⊆ insert e (DA ∪ DB))
    (allowed : ∀ f ∈ F, ¬ Blocked g (insert (A ∪ B) (lf ∪ rf)) R f) : Separated g F x y := by
  have ha : ¬ Disjoint A R := fun h => disjoint_left.mp h hx hxr
  have hb : ¬ Disjoint B R := fun h => disjoint_left.mp h hy hyr
  have hn : e ∉ F := fun hf => allowed e hf ((blocked_merge p q dis cross).mpr ⟨ha,hb⟩)
  refine ⟨A,hx,fun h => disjoint_left.mp dis h hy,?_⟩
  intro f hf
  apply cut_iff_not.mpr
  rcases mem_union.mp ((mem_insert.mp (sub hf)).resolve_left (fun h => hn (h ▸ hf))) with hl | hr
  · obtain ⟨ha,hb⟩ := p.ends f hl
    exact iff_of_true ha hb
  · obtain ⟨ha,hb⟩ := q.ends f hr
    exact iff_of_false (fun h => disjoint_left.mp dis h ha) (fun h => disjoint_left.mp dis h hb)

/-- Every pair of distinct surviving roots is separated even in an arbitrary
subset of the unblocked edges. This proves the at-most-one-root half of
Lemma 4.1 (and remains valid after pruning and parity cancellation). -/
theorem History.separates_roots (history : History g Q W D fam) :
    ∀ F ⊆ D, (∀ e ∈ F, ¬ Blocked g fam R e) →
      ∀ x ∈ W, ∀ y ∈ W, x ∈ R → y ∈ R → x ≠ y → Separated g F x y := by
  induction history with
  | start W h =>
    intro F hF _ x hx y hy hxr hyr hne
    have h : F = ∅ := subset_empty.mp hF
    exact ⟨{x},mem_singleton_self _,fun hr => hne (mem_singleton.mp hr).symm,by simp [h]⟩
  | @merge A B DA DB lf rf p q dis e cross ih jh =>
    intro F sub allowed x hx y hy hxr hyr hne
    have xy : ∃ u ∈ A, ∃ v ∈ B,
        (g.a e = u ∧ g.b e = v) ∨ (g.b e = u ∧ g.a e = v) := by
      rcases cross with ⟨ha,hb⟩ | ⟨hb,ha⟩
      · exact ⟨_,ha,_,hb,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨_,hb,_,ha,Or.inr ⟨rfl,rfl⟩⟩
    obtain ⟨u,hu,v,hv,hcross⟩ := xy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · have hallow (f : E) (hf : f ∈ F ∩ DA) : ¬ Blocked g lf R f := by
        intro h
        exact allowed f (mem_inter.mp hf).1 ((blocked_child_left p q dis (mem_inter.mp hf).2).mpr h)
      exact extend_separation p q dis hu hv hcross sub hx hy (ih _ inter_subset_right hallow x hx y hy hxr hyr hne)
    · exact opposite_separation p q dis hx hy hxr hyr cross sub allowed
    · have hsub : F ⊆ insert e (DB ∪ DA) := by simpa [union_comm] using sub
      have hallow : ∀ e ∈ F, ¬ Blocked g (insert (B ∪ A) (rf ∪ lf)) R e := by simpa [union_comm] using allowed
      exact opposite_separation q p dis.symm hx hy hxr hyr (cross.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)) hsub hallow
    · have hallow (f : E) (hf : f ∈ F ∩ DB) : ¬ Blocked g rf R f := by
        intro h
        exact allowed f (mem_inter.mp hf).1 ((blocked_child_right p q dis (mem_inter.mp hf).2).mpr h)
      have hsub : F ⊆ insert e (DB ∪ DA) := by simpa [union_comm] using sub
      exact extend_separation q p dis.symm hv hu (hcross.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm))
        hsub hx hy (jh _ inter_subset_right hallow x hx y hy hxr hyr hne)


omit [DecidableEq V] [DecidableEq E] [Fintype E] in
private theorem reach_trans {a b c : V} (h : Reach g F a b) (k : Reach g F b c) : Reach g F a c := by
  induction h with
  | refl => exact k
  | step he hp _ ih => exact Reach.step he hp (ih k)

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
private theorem reach_symm {a b : V} (h : Reach g F a b) : Reach g F b a := by
  induction h with
  | refl => exact Reach.refl _
  | @step v u w e he hp path ih =>
    exact reach_trans ih (Reach.step he (hp.elim (fun h => Or.inr h) (fun h => Or.inl h)) (Reach.refl _))

omit [DecidableEq E] in
private theorem reach_support (h : Rooted g W R F) {a b : V} (p : Reach g F a b) (ha : a ∈ W) : b ∈ W := by
  induction p with
  | refl => exact ha
  | @step v u w e he hp path ih =>
    obtain ⟨hl,hr⟩ := h.supp e he
    exact ih (hp.elim (fun h => h.2 ▸ hr) (fun h => h.1 ▸ hl))

/-- The selected, unpruned forest has exactly one reachable root in each
component meeting R. Isolated roots are included. Acyclicity is also
proved, in the no-nonempty-even-subgraph formulation. -/
theorem History.one_root (history : History g Q W D fam) (hQ : Q ⊆ R) (hR : ¬ Disjoint W R) :
    ∃ F ⊆ D, ∃ head, Result g fam W R F head ∧
      (∀ e ∈ D, e ∈ F ↔ ¬ Blocked g fam R e) ∧
      (∀ H ⊆ F, (∀ S : Finset V, Even (H ∩ g.cut S).card) → H = ∅) ∧
      ∀ v ∈ W, ∃ a ∈ R, Reach g F v a ∧ ∀ b ∈ R, Reach g F v b → a = b := by
  obtain ⟨F,sub,head,h,hExact⟩ := history.scan_exact R hQ hR
  refine ⟨F,sub,head,h,hExact,fun H hs he => history.acyclic H (Subset.trans hs sub) he,?_⟩
  intro v hv
  obtain ⟨a,ha,pa⟩ := h.rooted.reach v hv
  refine ⟨a,ha,pa,?_⟩
  intro b hb pb
  by_contra hn
  have haw := reach_support h.rooted pa hv
  have hbw := reach_support h.rooted pb hv
  have hallow (e : E) (he : e ∈ F) : ¬ Blocked g fam R e := (hExact e (sub he)).mp he
  have hsep := history.separates_roots F sub hallow a haw b hbw ha hb hn
  exact separated_forbidden hsep (reach_trans (reach_symm pa) pb)

/-- All recorded edges are kept in a rootless final component. They span
it and any two vertices are connected. This uses the temporary-root
method and covers the isolated singleton case. -/
theorem History.rootless_connected (history : History g Q W D fam)
    (hQ : Q ⊆ R) (hR : Disjoint W R) :
    (∀ e ∈ D, ¬ Blocked g fam R e) ∧ ∀ v ∈ W, ∀ w ∈ W, Reach g D v w := by
  refine ⟨fun _ _ => not_blocked history hR,?_⟩
  intro v hv w hw
  obtain ⟨F,sub,head,res,he⟩ := history.scan_exact (insert w R) (Subset.trans hQ (subset_insert _ _))
    (fun h => disjoint_left.mp h hw (mem_insert_self _ _))
  have eq : F = D := by
    apply Subset.antisymm sub
    exact fun e h => (he e h).mpr (not_blocked_temp history hR)
  obtain ⟨b,hb,path⟩ := res.rooted.reach v hv
  have hbw := reach_support res.rooted path hv
  have heq : b = w := (mem_insert.mp hb).resolve_right (fun hr => disjoint_left.mp hR hbw hr)
  simpa [eq,heq] using path
end PCTSP.Scan
