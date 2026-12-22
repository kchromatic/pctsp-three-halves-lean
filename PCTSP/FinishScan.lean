module

public import PCTSP.Scan
public import PCTSP.Finished
public import PCTSP.Terminals
public import PCTSP.SecondScan

@[expose] public section

/-!
Applying the merger scan, pruning and rescan proofs to both completed growths.
Everything supplied to the accounting lemmas is derived here from a Finished
growth and, for the second scan, a choice of joining edges.
-/
namespace PCTSP.Growth
open Finset Scan

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {Q R K : Finset V} {c : E → ℚ} {π β : V → ℚ} {r : V}

namespace Forest
variable (f : Forest g Q)

/-- The vertices of marked final components. -/
def live (R : Finset V) (A : Finset V) : Finset V := if Disjoint A R then ∅ else A

omit [DecidableEq E] [Fintype E] in
theorem live_sub (R A : Finset V) : live R A ⊆ A := by
  unfold live
  split
  · exact empty_subset _
  · exact Subset.refl _

def survivors (R : Finset V) : Finset V := f.P.biUnion (live R)

omit [Fintype E] in
theorem retains (R : Finset V) : R ⊆ f.survivors R := by
  intro v hv
  obtain ⟨A,hA,hvA⟩ := f.cover v
  have hn : ¬ Disjoint A R := fun h => disjoint_left.mp h hvA hv
  exact mem_biUnion.mpr ⟨A,hA,by simpa [live,hn] using hvA⟩

omit [Fintype E] in
theorem lost (R : Finset V) (v : V) (hv : v ∉ f.survivors R) :
    ∃ C ∈ f.P, Disjoint C R ∧ v ∈ C ∧ Disjoint C (f.survivors R) := by
  obtain ⟨A,hA,hva⟩ := f.cover v
  have d : Disjoint A R := by
    by_contra hn
    exact hv (mem_biUnion.mpr ⟨A,hA,by simpa [live,hn] using hva⟩)
  refine ⟨A,hA,d,hva,disjoint_left.mpr fun w hw he => ?_⟩
  obtain ⟨B,hB,hb⟩ := mem_biUnion.mp he
  have eq := f.unique _ hA _ hB w hw (live_sub _ _ hb)
  subst B
  simp [live,d] at hb

private theorem each (hq : Q ⊆ R) (A : Finset V) (hA : A ∈ f.P) :
    ∃ L ⊆ f.Dof A, ∃ head, Result g (f.famOf A) (live R A) R L head := by
  unfold live
  split_ifs with d
  · refine ⟨∅,empty_subset _,g.a,⟨by simp,by simp⟩,⟨by simp,?_,?_⟩⟩
    · intro S hs e k he; simp [Enters] at he
    · intro S hs e he; simp [Enters] at he
  · obtain ⟨L,hl,u,hu,_⟩ := (f.hist A hA).scan R hq d
    exact ⟨L,hl,u,hu⟩

private theorem combine (hq : Q ⊆ R) (P : Finset (Finset V)) (hp : P ⊆ f.P) :
    ∃ F ⊆ P.biUnion f.Dof, ∃ head,
      Result g (P.biUnion f.famOf) (P.biUnion (live R)) R F head := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty]
    exact ⟨∅,Subset.refl _,g.a,⟨by simp,by simp⟩,⟨by simp,by simp,by simp⟩⟩
  | @insert A P ha ih =>
    have hA := hp (mem_insert_self A P)
    have hps : P ⊆ f.P := Subset.trans (subset_insert _ _) hp
    obtain ⟨L,hl,u,p⟩ := f.each hq A hA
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

theorem select (hq : Q ⊆ R) :
    ∃ F ⊆ f.D, ∃ head, Result g f.fam (f.survivors R) R F head :=
  f.combine hq f.P (Subset.refl _)

end Forest

namespace Finished
variable [Fintype V] {flag : Bool}

/-- Predicate used by pruning; disjointness from the base follows because
only sets disjoint from all marks are pruned. -/
def inactiveSet (d : Finished g Q flag c β) (S : Finset V) : Prop :=
  S ∈ d.f.fam ∧ d.grow S < d.elapsed S

theorem excluded (d : Finished g Q flag c β) (hq : Q ⊆ R)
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


/-- The accounting instance of the second, inactive-base growth. -/
def second (d : Finished g K false c (fun v => π v / 4)) : Second.Growth g K c π where
  fam := d.f.fam
  elapsed := d.elapsed
  dur := d.grow
  pay := d.pay
  D := d.f.D
  equal := d.equal
  short := d.short
  outside := d.inactive rfl
  payNonneg := d.positive
  payLocal := by
    intro S hs v hv
    exact le_antisymm (le_of_not_gt fun h => hv (d.member S hs v h)) (d.positive S hs v)
  time := by
    intro S hs
    rw [d.paid S hs]
    split_ifs with h
    · rfl
    · exact le_antisymm (d.nonneg S hs) (le_of_not_gt fun p => h (d.inactive rfl S hs p))
  budget := d.budget
  feasible := d.load
  tight := d.tight

/-- All conclusions of scanning the second growth at arbitrary valid marks. -/
theorem scan (d : Finished g K false c (fun v => π v / 4)) (J : E → ℚ) (R : Finset V)
    (hk : K ⊆ R) (ends : ∀ e, J e ≠ 0 → g.a e ∈ R ∧ g.b e ∈ R) :
    ∃ W F head, Second.Scanned d.second J R W F head ∧ Rooted g W R F := by
  obtain ⟨L,hl,u,q⟩ := d.f.select hk
  obtain ⟨W,F,p⟩ := prune d.inactiveSet (d.f.retains R) q.rooted
  have guard := q.guard.sub p.edges
  refine ⟨W,F,u,?_,p.rooted⟩
  refine ⟨hk,ends,p.marks,Subset.trans p.edges hl,guard.ends,?_,guard.one,guard.zero,
    fun S hs hi => p.boundary S ⟨hs,hi⟩,?_,?_⟩
  · intro e he
    rcases guard.ends e he with ha|hb
    · rw [ha]; exact (p.rooted.supp e he).1
    · rw [hb]; exact (p.rooted.supp e he).2
  · exact fun v hv => (d.excluded hk p v hv).1
  · exact fun S hs v hv => (d.excluded hk p v hv).2 S hs

theorem spanning_history (d : Finished g {r} true c β) :
    History g {r} univ d.f.D d.f.fam := by
  have h := d.spanning rfl
  have hist := d.f.hist univ (by rw [h]; simp)
  simpa [Forest.D,Forest.fam,h] using hist

theorem all_live (d : Finished g {r} true c β) :
    d.f.survivors {r} = univ := by
  simp [Forest.survivors,d.spanning rfl, Forest.live]

theorem rescan (d : Finished g {r} true c β) {B : Finset E}
    (p : Pruned g (d.f.survivors {r}) {r} d.f.D d.inactiveSet K B)
    (R : Finset V) (hrk : R ⊆ K) (hr : r ∈ R) :
    Nonempty (First.Rescan g d.f.fam K R B) := by
  have hq : ({r} : Finset V) ⊆ R := singleton_subset_iff.mpr hr
  have hit : ¬ Disjoint (univ : Finset V) R := fun h =>
    disjoint_left.mp h (mem_univ r) hr
  obtain ⟨L,hl,u,q,_⟩ := d.spanning_history.scan R hq hit
  have root : Rooted g (d.f.survivors {r}) R L := by rw [d.all_live]; exact q.rooted
  obtain ⟨F,hf,hb,hroot⟩ := p.restr _ hrk hq _ hl root
  have guard := q.guard.sub hf
  exact ⟨⟨F,u,hb,guard.ends,hroot.reach,guard.one,
    fun S hs h => guard.zero S hs (fun j => h j.symm)⟩⟩

/-- Existence of the whole first trace, including the rescans for every
subsequent threshold. -/
theorem first (d : Finished g {r} true c β) :
    ∃ K T B, Nonempty (First.Trace g r c β K T B) := by
  have hit : ¬ Disjoint (univ : Finset V) {r} := fun h =>
    disjoint_left.mp h (mem_univ r) (mem_singleton_self _)
  obtain ⟨L,_,u,q,all⟩ := d.spanning_history.scan {r} (Subset.refl _) hit
  have eq := all (by simp)
  subst L
  have root : Rooted g (d.f.survivors {r}) {r} d.f.D := by rw [d.all_live]; exact q.rooted
  obtain ⟨K,B,p⟩ := prune d.inactiveSet (d.f.retains {r}) root
  obtain ⟨T,ht,hpar⟩ := Model.terminals p.rooted.supp
  have guard := q.guard.sub p.edges
  refine ⟨K,T,B,⟨⟨d.f.fam,d.elapsed,d.grow,d.pay,u,d.equal,d.nonneg,d.short,d.load,
    fun e he => d.tight e (p.edges he),?_,d.positive,d.member,d.budget,?_,?_,
    p.marks (mem_singleton_self _),p.rooted.supp,ht,hpar,guard.ends,guard.one,?_,?_,
    fun R hrk hr => Classical.choice (d.rescan p R hrk hr)⟩⟩⟩
  · intro S hs
    rw [d.paid _ hs]
    by_cases h : r ∈ S <;> simp [h]
  · exact fun v hv => (d.excluded (Subset.refl _) p v hv).1
  · intro S hs v hv h
    exact ((d.excluded (Subset.refl _) p v hv).2 S hs (ne_of_gt h)).symm
  · intro S hs hr
    exact guard.zero S hs (fun h => disjoint_left.mp h hr (mem_singleton_self _))
  · intro S hs hi hr hn
    exact p.boundary _ ⟨hs,hi⟩ (disjoint_singleton_right.mpr hr) (fun h => hn h.symm)

end Finished
end PCTSP.Growth
