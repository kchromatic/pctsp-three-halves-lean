module

public import PCTSP.Assembly
public import PCTSP.Interiors
public import PCTSP.FinishScan
public import PCTSP.Route
public import PCTSP.TwinRound
public import PCTSP.Closure

@[expose] public section

namespace PCTSP.Model
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Graph V E} {r : V} {c : E → ℚ} {π β : V → ℚ}

/-- Completion of a specified first trace. Keeping the projection equation
here makes it possible to reason about this particular growth, as opposed
to an unspecified output satisfying the approximation theorem. -/
theorem complete_from_tree {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4)) :
    ∃ a : Run g r c π β, a.B = B ∧ a.K = K ∧ a.T = T ∧
      a.tree.grow = tree.grow ∧ a.tree.elapsed = tree.elapsed ∧ a.tree.pay = tree.pay := by
  let a := d.second
  let U := a.active
  let l := fun e => c e - Second.load g U a.dur e
  have hn : ∀ e, 0 ≤ l e := by
    intro e
    unfold l U
    rw [a.load_active]
    exact sub_nonneg.mpr (a.feasible e)
  have ht : ∀ e ∈ d.f.D, l e = 0 := by
    intro e he
    unfold l U
    rw [a.load_active,a.tight e he,sub_self]
  have hu : U ⊆ d.f.fam := filter_subset _ _
  have hpos : ∀ S ∈ U, 0 < a.dur S := fun _ h => (mem_filter.mp h).2
  have hq : ∀ S ∈ U, Disjoint S K := fun S h => a.outside S (hu h) (hpos S h)
  have hlam := fun (A : Finset V) (ha : A ∈ U) (C : Finset V) (hC : C ∈ U) =>
    d.f.laminar A (hu ha) C (hu hC)
  have hf := d.f.free hu hq ht
  have hB := Interpolation.admissible_ind (show Join g T B from tree.parity)
  obtain ⟨J,hJ,hmin,uniform⟩ := TwinStep.uniform hlam
    (fun S h => ((hq S h).mono_right tree.terminals).symm) hf hn
    (w := a.dur) (fun S h => (hpos S h).le)
    (z := ind B) ⟨fun e => (hB.1 e).1,hB.2⟩
  have hs : ∀ e, ind J e ≠ 0 → g.a e ∈ marks g K J ∧ g.b e ∈ marks g K J := by
    intro e he
    have h : e ∈ J := by by_contra hj; simp [ind,hj] at he
    exact ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h)),
      mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h))⟩
  obtain ⟨W,F,head,sc,root⟩ := d.scan (ind J) (marks g K J) subset_union_left hs
  exact ⟨⟨K,T,B,tree,a,J,W,F,head,sc,root,hJ,hmin,
    fun z hz ho => uniform z ⟨hz,ho⟩⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Complete both scans and optimize over actual joins. The first run
does not depend on the comparison vector. -/
theorem construct (_conn : Connected g)
    (first : Growth.Finished g {r} true c β)
    (second : ∀ K : Finset V, r ∈ K →
      Nonempty (Growth.Finished g K false c (fun v => π v / 4))) :
    Nonempty (Run g r c π β) := by
  obtain ⟨K,T,B,⟨tree⟩⟩ := first.first
  obtain ⟨d⟩ := second K tree.root
  obtain ⟨run,_⟩ := complete_from_tree tree d
  exact ⟨run⟩

/-- An actual second closed walk is compared with the first; the cheaper
one witnesses the strictly improved objective. -/
theorem adaptive {x : E → ℚ} {y : V → ℚ} {ε : ℚ}
    (a : Run g r c π (fun v => Transfer.rho (y v) * π v))
    (ej : JoinDomination g a.T) (p : Feasible g r x y)
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hr : Route g r c ε) :
    ∃ W n, Walk g r r W n ∧ value c π W n ≤ (3/2 - ε^3/24) * lp c π y x := by
  let L : Finset V × (E → ℕ) → ℚ := fun w => cost c (counts w.2)
  let good : Finset V × (E → ℕ) → Prop := fun w => Walk g r r w.1 w.2
  obtain ⟨b,_,_,hw,hcost⟩ := Transfer.reduction g r c x π y L Prod.fst good he he'
    hc p.hx hp p.hy1 p.hyr p.hcut a.K (a.W,a.output) a.walk (a.bound ej p) (by
      intro H z h1 h2 h3
      obtain ⟨W,n,h4,h5,h6⟩ := hr H z h1 h2 h3
      exact ⟨(W,n),h4,h5,h6⟩)
  let w := Transfer.cheaper (Transfer.objective L Prod.fst π) (a.W,a.output) b
  exact ⟨w.1,w.2,hw,hcost⟩

end PCTSP.Model
