module

public import PCTSP.FinishScan
public import PCTSP.UniqueRootV6

@[expose] public section

/-! Use the exact-unblocked replay (and hence one-root-per-tree theorem)
for both finished growths. The pruning and payment arguments are reused. -/
namespace PCTSP.Growth
open Finset Scan

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {Q R K : Finset V} {c : E → ℚ} {π β : V → ℚ} {r : V}

namespace Forest
variable (f : Forest g Q)

private theorem each_v6 (hq : Q ⊆ R) (A : Finset V) (hA : A ∈ f.P) :
    ∃ L ⊆ f.Dof A, ∃ head, Result g (f.famOf A) (live R A) R L head := by
  unfold live
  split_ifs with d
  · refine ⟨∅,empty_subset _,g.a,⟨by simp,by simp⟩,⟨by simp,?_,?_⟩⟩
    · intro S hs e k he; simp [Enters] at he
    · intro S hs e he; simp [Enters] at he
  · obtain ⟨L,hl,u,hu,_,_,_⟩ := (f.hist A hA).one_root hq d
    exact ⟨L,hl,u,hu⟩

private theorem combine_v6 (hq : Q ⊆ R) (P : Finset (Finset V)) (hp : P ⊆ f.P) :
    ∃ F ⊆ P.biUnion f.Dof, ∃ head,
      Result g (P.biUnion f.famOf) (P.biUnion (live R)) R F head := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty]
    exact ⟨∅,Subset.refl _,g.a,⟨by simp,by simp⟩,⟨by simp,by simp,by simp⟩⟩
  | @insert A P ha ih =>
    have hA := hp (mem_insert_self A P)
    have hps : P ⊆ f.P := Subset.trans (subset_insert _ _) hp
    obtain ⟨L,hl,u,p⟩ := f.each_v6 hq A hA
    obtain ⟨H,hr,w,q⟩ := ih hps
    have d : Disjoint A (P.biUnion id) := by
      refine disjoint_left.mpr fun v hv hv' => ?_
      obtain ⟨B,hb,hvb⟩ := mem_biUnion.mp hv'
      exact ha ((f.unique _ hA _ (hps hb) v hv hvb).symm ▸ hb)
    have right : P.biUnion (live R) ⊆ P.biUnion id := by
      intro v hv
      obtain ⟨B,hb,hvb⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨B,hb,live_sub _ _ hvb⟩
    have all (S) (hs : S ∈ P.biUnion f.famOf) : S ⊆ P.biUnion id := by
      obtain ⟨B,hb,hs⟩ := mem_biUnion.mp hs
      exact fun _ hv => mem_biUnion.mpr ⟨B,hb,(f.hist B (hps hb)).sub S hs hv⟩
    obtain ⟨head,h⟩ := Result.pair p q d (live_sub _ _) right (f.hist _ hA).sub all
    simp only [biUnion_insert]
    exact ⟨L ∪ H,union_subset_union hl hr,head,h⟩

theorem select_v6 (hq : Q ⊆ R) :
    ∃ F ⊆ f.D, ∃ head, Result g f.fam (f.survivors R) R F head :=
  f.combine_v6 hq f.P (Subset.refl _)

end Forest

namespace Finished
variable [Fintype V] {flag : Bool}

private theorem excluded_v6 (d : Finished g Q flag c β) (hq : Q ⊆ R)
    {D B : Finset E} (h : Pruned g (d.f.survivors R) R D d.inactiveSet K B)
    (v : V) (hv : v ∉ K) :
    (∑ S ∈ d.f.fam, d.pay S v) = β v ∧
      (∀ S ∈ d.f.fam, d.pay S v ≠ 0 → Disjoint S K) := by
  by_cases hw : v ∈ d.f.survivors R
  · obtain ⟨C,⟨hc,hi⟩,hr,hvC,hk⟩ := h.removed v hw hv
    obtain ⟨spent,loc⟩ := d.frozen C hc hi (hr.mono_right hq) v hvC
    exact ⟨spent,fun S hs hp => hk.mono_left (loc S hs hp)⟩
  · obtain ⟨C,hc,hr,hvC,hwc⟩ := d.f.lost R v hw
    obtain ⟨spent,loc⟩ := d.final C hc (hr.mono_right hq) v hvC
    exact ⟨spent,fun S hs hp => Disjoint.mono (loc S hs hp) h.sub hwc⟩


/-- All conclusions of scanning the second growth at arbitrary valid marks. -/
theorem scan_v6 (d : Finished g K false c (fun v => π v / 4)) (J : E → ℚ) (R : Finset V)
    (hk : K ⊆ R) (ends : ∀ e, J e ≠ 0 → g.a e ∈ R ∧ g.b e ∈ R) :
    ∃ W F head, Second.Scanned d.second J R W F head ∧ Rooted g W R F := by
  obtain ⟨L,hl,u,q⟩ := d.f.select_v6 hk
  obtain ⟨W,F,p⟩ := prune d.inactiveSet (d.f.retains R) q.rooted
  have guard := q.guard.sub p.edges
  refine ⟨W,F,u,?_,p.rooted⟩
  refine ⟨hk,ends,p.marks,Subset.trans p.edges hl,guard.ends,?_,guard.one,guard.zero,
    fun S hs hi => p.boundary S ⟨hs,hi⟩,?_,?_⟩
  · intro e he
    rcases guard.ends e he with ha|hb
    · rw [ha]; exact (p.rooted.supp e he).1
    · rw [hb]; exact (p.rooted.supp e he).2
  · exact fun v hv => (d.excluded_v6 hk p v hv).1
  · exact fun S hs v hv => (d.excluded_v6 hk p v hv).2 S hs

private theorem spanning_history_v6 (d : Finished g {r} true c β) :
    History g {r} univ d.f.D d.f.fam := by
  have h := d.spanning rfl
  have hist := d.f.hist univ (by rw [h]; simp)
  simpa [Forest.D,Forest.fam,h] using hist

private theorem all_live_v6 (d : Finished g {r} true c β) :
    d.f.survivors {r} = univ := by
  simp [Forest.survivors,d.spanning rfl, Forest.live]

private theorem rescan_v6 (d : Finished g {r} true c β) {B : Finset E}
    (p : Pruned g (d.f.survivors {r}) {r} d.f.D d.inactiveSet K B)
    (R : Finset V) (hrk : R ⊆ K) (hr : r ∈ R) :
    Nonempty (First.Rescan g d.f.fam K R B) := by
  have hq : ({r} : Finset V) ⊆ R := singleton_subset_iff.mpr hr
  have hit : ¬ Disjoint (univ : Finset V) R := fun h =>
    disjoint_left.mp h (mem_univ r) hr
  obtain ⟨L,hl,u,q,_,_,_⟩ := d.spanning_history_v6.one_root hq hit
  have root : Rooted g (d.f.survivors {r}) R L := by rw [d.all_live_v6]; exact q.rooted
  obtain ⟨F,hf,hb,hroot⟩ := p.restr _ hrk hq _ hl root
  have guard := q.guard.sub hf
  exact ⟨⟨F,u,hb,guard.ends,hroot.reach,guard.one,
    fun S hs h => guard.zero S hs (fun j => h j.symm)⟩⟩

/-- Existence of the whole first trace, including the rescans for every
subsequent threshold. -/
theorem first_v6 (d : Finished g {r} true c β) :
    ∃ K T B, Nonempty (First.Trace g r c β K T B) := by
  have hit : ¬ Disjoint (univ : Finset V) {r} := fun h =>
    disjoint_left.mp h (mem_univ r) (mem_singleton_self _)
  obtain ⟨L,hL,u,q,hex,_,_⟩ := d.spanning_history_v6.one_root (R := {r}) (Subset.refl _) hit
  have eq : L = d.f.D := by
    apply Subset.antisymm hL
    intro e he
    apply (hex e he).mpr
    rintro ⟨A,hA,B,hB,hdis,hAR,hBR,_,_⟩
    obtain ⟨v,hv,hrv⟩ := not_disjoint_iff.mp hAR
    obtain ⟨w,hw,hrw⟩ := not_disjoint_iff.mp hBR
    have hv' := mem_singleton.mp hrv
    have hw' := mem_singleton.mp hrw
    subst v
    subst w
    exact disjoint_left.mp hdis hv hw
  subst L
  have root : Rooted g (d.f.survivors {r}) {r} d.f.D := by rw [d.all_live_v6]; exact q.rooted
  obtain ⟨K,B,p⟩ := prune d.inactiveSet (d.f.retains {r}) root
  obtain ⟨T,ht,hpar⟩ := Model.terminals p.rooted.supp
  have guard := q.guard.sub p.edges
  refine ⟨K,T,B,⟨⟨d.f.fam,d.elapsed,d.grow,d.pay,u,d.equal,d.nonneg,d.short,d.load,
    fun e he => d.tight e (p.edges he),?_,d.positive,d.member,d.budget,?_,?_,
    p.marks (mem_singleton_self _),p.rooted.supp,ht,hpar,guard.ends,guard.one,?_,?_,
    fun R hrk hr => Classical.choice (d.rescan_v6 p R hrk hr)⟩⟩⟩
  · intro S hs
    rw [d.paid _ hs]
    by_cases h : r ∈ S <;> simp [h]
  · exact fun v hv => (d.excluded_v6 (Subset.refl _) p v hv).1
  · intro S hs v hv h
    exact ((d.excluded_v6 (Subset.refl _) p v hv).2 S hs (ne_of_gt h)).symm
  · intro S hs hr
    exact guard.zero S hs (fun h => disjoint_left.mp h hr (mem_singleton_self _))
  · intro S hs hi hr hn
    exact p.boundary _ ⟨hs,hi⟩ (disjoint_singleton_right.mpr hr) (fun h => hn h.symm)

end Finished
end PCTSP.Growth
