module

public import PCTSP.AssemblyV6
public import PCTSP.FinishScanV6
public import PCTSP.ExecutableLoopV6

@[expose] public section

/-! Compose the latest epigraph and exact-step rounding results with
the two growth histories and the undirected approximation analysis. -/
namespace PCTSP.Model
open Finset Interpolation
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Graph V E} {r : V} {c : E → ℚ} {π β : V → ℚ}

/-- Structural properties derived from a second growth. -/
private theorem pricing_data {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4)) :
    let a := d.second
    let U := a.active
    let l := fun e => c e - Second.load g U a.dur e
    (∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C) ∧
      (∀ S ∈ U, Disjoint T S) ∧ Contraction.FreeInterior g U l ∧
      (∀ e, 0 ≤ l e) ∧ (∀ S ∈ U, 0 ≤ a.dur S) := by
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
  exact ⟨hlam,fun S h => ((hq S h).mono_right tree.terminals).symm,
    d.f.free hu hq ht,hn,fun S h => (hpos S h).le⟩

/-- Complete a given pair of growth histories using the supplied join,
provided its optimum and minimality certificates hold. -/
private theorem finishWithJoin {K T : Finset V} {B J : Finset E}
    (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4))
    (hbest : Best g T (fun e => c e - Second.load g d.second.active d.second.dur e)
      d.second.active d.second.dur J) (hmin : Minimal g T J)
    (huniform : ∀ z, EJ.Feas g T z →
      score g (fun e => c e - Second.load g d.second.active d.second.dur e) d.second.active d.second.dur J ≤
      energy g (fun e => c e - Second.load g d.second.active d.second.dur e) d.second.active d.second.dur z) :
    ∃ a : Run g r c π β, a.B = B ∧ a.K = K ∧ a.T = T ∧ a.J = J := by
  have hs : ∀ e, ind J e ≠ 0 → g.a e ∈ marks g K J ∧ g.b e ∈ marks g K J := by
    intro e he
    have h : e ∈ J := by by_contra hj; simp [ind,hj] at he
    exact ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h)),
      mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h))⟩
  obtain ⟨W,F,head,sc,root⟩ := d.scan_v6 (ind J) (marks g K J) subset_union_left hs
  exact ⟨⟨K,T,B,tree,d.second,J,W,F,head,sc,root,hbest,hmin,
    fun z hz ho => huniform z ⟨hz,ho⟩⟩,rfl,rfl,rfl,rfl⟩

/-- The main construction uses an attained epigraph optimum and the
exact interpolation rule of Algorithm 2. The trace is retained in the
conclusion, including its number of calls. -/
theorem complete_from_tree_epigraph_v6 {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4)) :
    let b := d.second
    let U := b.active
    let l := fun e => c e - Second.load g U b.dur e
    ∃ (a : Run g r c π β) (z : E → ℚ) (s : Finset V → ℚ) (n : ℕ), a.B = B ∧ a.K = K ∧ a.T = T ∧
      EpigraphV6.Optimal g T l U b.dur z s ∧
      DiscountedV6.ExactExecution g T l U b.dur (TwinStep.clip z) n a.J ∧ n ≤ U.card + 1 := by
  obtain ⟨hlam,ht,hf,hl,hw⟩ := pricing_data tree d
  have hB := admissible_ind (show Join g T B from tree.parity)
  have hz0 : EJ.Feas g T (ind B) := ⟨fun e => (hB.1 e).1,hB.2⟩
  obtain ⟨z,s,hopt⟩ := EpigraphV6.optimum_of_polyhedron hl hw hz0
  have hz : EJ.Feas g T z := ⟨fun e => (hopt.1.1.1 e).1,hopt.1.1.2⟩
  obtain ⟨n,J,hex,hj,hm,hcost,hn⟩ := DiscountedV6.exact_rounding hlam ht hf hl hw hz
  obtain ⟨hb,huniform⟩ := hopt.rounded_best hl hw hj hcost
  obtain ⟨a,haB,haK,haT,haJ⟩ := finishWithJoin tree d hb hm huniform
  exact ⟨a,z,s,n,haB,haK,haT,hopt,by rw [haJ]; exact hex,hn⟩

/-- Supplied exact LP optimizer and deterministic direction rule can be
used directly: the join selected by the executable loop is exactly the
join in the resulting PCTSP run. -/
theorem complete_from_tree_with_solver_v6 {K T : Finset V} {B : Finset E}
    (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4)) :
    let b := d.second
    let U := b.active
    let l := fun e => c e - Second.load g U b.dur e
    ∀ pick, ExecutableLoopV6.DirectionRule g T l U b.dur pick →
      ∀ z s, EpigraphV6.Optimal g T l U b.dur z s →
        ∃ (a : Run g r c π β) (n : ℕ), a.B = B ∧ a.K = K ∧ a.T = T ∧
          ExecutableLoopV6.solve g U pick z = some (n,a.J) ∧
          DiscountedV6.ExactExecution g T l U b.dur (TwinStep.clip z) n a.J ∧ n ≤ U.card + 1 := by
  intro b U l pick rule z s hopt
  obtain ⟨_,ht,_,hl,hw⟩ := pricing_data tree d
  obtain ⟨n,J,he,hex,hb,hm,huniform,hn⟩ := ExecutableLoopV6.solve_optimal rule ht hl hw hopt
  obtain ⟨a,haB,haK,haT,haJ⟩ := finishWithJoin tree d hb hm huniform
  exact ⟨a,n,haB,haK,haT,by rw [haJ]; exact he,by rw [haJ]; exact hex,hn⟩

/-- Runs from the current manuscript: the join is obtained from the
epigraph LP and exact rounding, not from an integral optimum search. -/
theorem exists_run_epigraph_v6 (r : V) (conn : Connected g) (hc : ∀ e, 0 ≤ c e)
    (hp : ∀ v, 0 ≤ π v) (hb : ∀ v, 0 ≤ β v) : Nonempty (Run g r c π β) := by
  obtain ⟨f⟩ := Growth.exists_finished g {r} true c β conn (singleton_nonempty _) hc hb
  obtain ⟨K,T,B,⟨tree⟩⟩ := f.first_v6
  obtain ⟨d⟩ := Growth.exists_finished g K false c (fun v => π v / 4)
    conn ⟨r,tree.root⟩ hc (fun v => div_nonneg (hp v) (by norm_num))
  obtain ⟨a,_,_,_,_,_,_,_,_,_⟩ := complete_from_tree_epigraph_v6 tree d
  exact ⟨a⟩

/-- Main theorem of the current proof, combining the new growth accounting,
the actual epigraph and the exact stopping rule. -/
theorem pctsp_epigraph_v6 (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧
      ∀ x y, Feasible g r x y → value c π W n ≤ 3/2 * lp c π y x := by
  obtain ⟨a⟩ := exists_run_epigraph_v6 r conn hc hp (β := fun v => 3 * π v / 8)
    (fun v => div_nonneg (mul_nonneg (by norm_num) (hp v)) (by norm_num))
  exact ⟨a.W,a.output,three_halves_v6 a hp⟩

theorem pctsp_real_epigraph_v6 (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ W n, Walk g r r W n ∧
      ∀ x y, RealFeasible g r x y → (value c π W n : ℝ) ≤ 3/2 * realLP c π y x := by
  obtain ⟨x,y,hf,hmin⟩ := lp_real_min g r hc hp
  obtain ⟨W,n,hw,hb⟩ := pctsp_epigraph_v6 g r c π conn hc hp
  refine ⟨W,n,hw,fun x' y' p => ?_⟩
  have hh : (value c π W n : ℝ) ≤ 3/2 * (lp c π y x : ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (hb x y hf)
  exact hh.trans (mul_le_mul_of_nonneg_left (hmin x' y' p) (by norm_num))

end PCTSP.Model
