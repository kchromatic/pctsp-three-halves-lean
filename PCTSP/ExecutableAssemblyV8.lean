module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import PCTSP.ActiveJoinInputV8
public import PCTSP.ExecutableRestoreV8
public import PCTSP.PointwiseAssemblyV7
public import PCTSP.ExecutableEulerV8
public import PCTSP.GrowthV8Trace

@[expose] public section

namespace PCTSP.ExecutableAssemblyV8
open Finset Model
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Bit-vector code for a region, in the supplied vertex order. -/
def regionKey (vs : List V) (C : Finset V) : List ℕ :=
  vs.map (fun v => if v ∈ C then 1 else 0)

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem regionKey_inj (vs : List V) (hv : ∀ v, v ∈ vs) :
    Function.Injective (regionKey vs) := by
  intro A B he
  ext v
  have hh := List.map_inj_left.mp he v (hv v)
  by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> simp [ha,hb] at hh ⊢

/-- Tagged edge code. Original edge labels are indexed in es;
split pair-edge labels use their live region membership vectors. -/
def edgeKey (vs : List V) (es : List E) : Twins.Edge (Finset V) E → List ℕ
  | .inl (e,p,q) => [0,es.idxOf e,p.toNat,q.toNat]
  | .inr C => 1 :: regionKey vs C

omit [Fintype V] [Fintype E] in
theorem edgeKey_inj (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) :
    Function.Injective (edgeKey vs es) := by
  intro a b hab
  cases a with
  | inl a =>
    obtain ⟨e,p,q⟩ := a
    cases b with
    | inr b => simp [edgeKey] at hab
    | inl b =>
      obtain ⟨e',p',q'⟩ := b
      simp only [edgeKey,List.cons.injEq, true_and, List.nil_eq, and_true] at hab
      obtain ⟨h1,h2,h3⟩ := hab
      have hh := (List.idxOf_inj (he e)).mp h1
      subst e'
      have hp : p = p' := by cases p <;> cases p' <;> simp [Bool.toNat] at h2 ⊢
      have hq : q = q' := by cases q <;> cases q' <;> simp [Bool.toNat] at h3 ⊢
      rw [hp,hq]
  | inr a =>
    cases b with
    | inl b => obtain ⟨e,p,q⟩ := b; simp [edgeKey] at hab
    | inr b =>
      simp only [edgeKey,List.cons.injEq,true_and] at hab
      rw [regionKey_inj vs hv hab]

/-- Sorted enumeration of the live edges; no ambient powerset scan. -/
def compactOrder (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (B : Finset (Finset V)) : List (↥(CompactTwins.liveEdges (E := E) B)) :=
  let key := fun e : ↥(CompactTwins.liveEdges (E := E) B) => edgeKey vs es e.val
  letI : LinearOrder (↥(CompactTwins.liveEdges (E := E) B)) :=
    LinearOrder.lift' key (fun _ _ h => Subtype.ext (edgeKey_inj vs es hv he h))
  univ.sort (· ≤ ·)

omit [Fintype V] in
theorem compactOrder_spec (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (B : Finset (Finset V)) :
    (compactOrder vs es hv he B).Nodup ∧ ∀ e, e ∈ compactOrder vs es hv he B := by
  unfold compactOrder
  exact ⟨sort_nodup _ _,fun _ => (mem_sort _).mpr (mem_univ _)⟩

/-- Sorted enumeration of the actual region family. -/
def regionOrderData (vs : List V) (hv : ∀ v, v ∈ vs) (U : Finset (Finset V)) :
    {xs : List (Finset V) // xs.Nodup ∧ ∀ C ∈ U, C ∈ xs} := by
  let r := fun A B : Finset V => regionKey vs A ≤ regionKey vs B
  letI : IsTrans (Finset V) r := ⟨fun _ _ _ a b => le_trans a b⟩
  letI : Std.Antisymm r := ⟨fun _ _ a b => regionKey_inj vs hv (le_antisymm a b)⟩
  letI : Std.Total r := ⟨fun A B => le_total (regionKey vs A) (regionKey vs B)⟩
  exact ⟨U.sort r,sort_nodup _ r,fun _ h => (mem_sort r).mpr h⟩

def regionOrder (vs : List V) (hv : ∀ v, v ∈ vs) (U : Finset (Finset V)) : List (Finset V) :=
  (regionOrderData vs hv U).val

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem regionOrder_spec (vs : List V) (hv : ∀ v, v ∈ vs) (U : Finset (Finset V)) :
    (regionOrder vs hv U).Nodup ∧ ∀ C ∈ U, C ∈ regionOrder vs hv U :=
  (regionOrderData vs hv U).property

/-- Computed common binary width. The sum bounds each numerator magnitude
and denominator; taking log2 avoids magnitude fuel. -/
def vectorWidth {A : Type} [Fintype A] (z : A → ℚ) : ℕ :=
  (∑ e, ((z e).num.natAbs + (z e).den)).log2 + 1

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem vectorWidth_spec {A : Type} [Fintype A] (z : A → ℚ) :
    ∀ e, Growth.InputBits (vectorWidth z) (z e) := by
  intro e
  have hb : (z e).num.natAbs + (z e).den ≤ ∑ j : A, ((z j).num.natAbs + (z j).den) :=
    single_le_sum (f := fun j : A => (z j).num.natAbs + (z j).den) (fun j _ => Nat.zero_le _) (mem_univ e)
  have hn : (∑ j : A, ((z j).num.natAbs + (z j).den)) ≠ 0 := by
    have := (z e).den_pos
    omega
  have hh := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  unfold vectorWidth Growth.InputBits
  omega

end PCTSP.ExecutableAssemblyV8

namespace PCTSP.ExecutableAssemblyV8
open Finset Model
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

abbrev AuxV (B : Finset (Finset V)) := ↥(CompactTwins.livePorts B)
abbrev AuxE (B : Finset (Finset V)) := ↥(CompactTwins.liveEdges (E := E) B)

def auxTerms (B : Finset (Finset V)) (Y : Finset V) : Finset (AuxV B) :=
  Compact.terminals (CompactTwins.livePorts B) (Twins.terms (TwinStep.tags Y) B)

/-- Exactly the two primitive contracts for the active-face solver,
with a supplied coordinate/row-loss bound M. No compact join solver,
discounted optimum, or choice of a valid direction is assumed. -/
structure CompactBackend (g : Graph V E) where
  M : Finset (Finset V) → ℕ
  sep : ∀ (B : Finset (Finset V)) (Y : Finset V), ActiveJoin.Point (AuxE (E := E) B) → Option (ActiveJoin.Row (auxTerms B Y) (AuxE (E := E) B))
  kernel : ∀ (B : Finset (Finset V)) (Y : Finset V), List (ActiveJoin.Row (auxTerms B Y) (AuxE (E := E) B)) → AuxE (E := E) B → ℤ
  positive : ∀ B, 0 < M B
  sep_ok : ∀ (B : Finset (Finset V)) (Y : Finset V), ActiveJoin.Sep (CompactTwins.graph g B) (auxTerms B Y) (sep B Y)
  kernel_ok : ∀ (B : Finset (Finset V)) (Y : Finset V), ActiveJoin.Kernel (CompactTwins.graph g B) (auxTerms B Y) (M B) (kernel B Y)

/-- Actual active-face execution on the compact split vector. -/
def runCompact (g : Graph V E) (backend : CompactBackend g)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (B : Finset (Finset V)) (Y : Finset V) (z c : E → ℚ) :
    Option (ActiveJoin.Solution (auxTerms B Y) (AuxE (E := E) B)) :=
  let x := CompactTwins.splitVector g B z
  ActiveJoin.run (CompactTwins.graph g B) (backend.sep B Y) (backend.kernel B Y)
    (CompactTwins.markedCost g B z c) x (backend.M B) (vectorWidth x)
    ((backend.M B).log2 + 1) (compactOrder vs es hv he B)

def linearPick (g : Graph V E) (backend : CompactBackend g)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (B : Finset (Finset V)) (Y : Finset V) (z c : E → ℚ) : Finset (AuxE (E := E) B) :=
  match runCompact g backend vs es hv he B Y z c with
  | some a => a.join
  | none => ∅

theorem runCompact_spec (g : Graph V E) (backend : CompactBackend g)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (B : Finset (Finset V)) (Y : Finset V) (z c : E → ℚ)
    (hb : Contraction.Blocks B) (ht : ∀ C ∈ B, Disjoint Y C)
    (hz : EJ.Feas g Y z) (hcap : ∀ C ∈ B, mass z (g.cut C) ≤ 2)
    (hc : ∀ e, 0 ≤ c e) :
    ∃ a, runCompact g backend vs es hv he B Y z c = some a ∧
      Join (CompactTwins.graph g B) (auxTerms B Y) a.join ∧
      cost (CompactTwins.markedCost g B z c) (ind a.join) ≤
        cost (CompactTwins.markedCost g B z c) (CompactTwins.splitVector g B z) := by
  obtain ⟨hn,ha⟩ := compactOrder_spec vs es hv he B
  have hM : backend.M B ≤ 2 ^ ((backend.M B).log2+1) :=
    ((Nat.log2_lt (backend.positive B).ne').mp (Nat.lt_succ_self _)).le
  obtain ⟨a,hs,hj,hc',_⟩ := ActiveJoin.run_spec
    (backend.sep_ok B Y) (backend.positive B) hM (backend.kernel_ok B Y)
    (CompactTwins.markedCost_nonneg g B Y z c hb ht hz hcap hc)
    (CompactTwins.capped_fractional g B Y z hb ht hz hcap)
    (vectorWidth_spec (CompactTwins.splitVector g B z))
    (compactOrder vs es hv he B) hn ha
  exact ⟨a,hs,hj,hc'⟩

theorem linearPick_spec (g : Graph V E) (backend : CompactBackend g)
    (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) :
    CompactTwins.LinearRule g (linearPick g backend vs es hv he) := by
  intro B Y z c hb ht hz cap hc
  obtain ⟨a,h,hj,hc'⟩ := runCompact_spec g backend vs es hv he B Y z c hb ht hz cap hc
  simpa [linearPick,h,auxTerms] using And.intro hj hc'

end PCTSP.ExecutableAssemblyV8

namespace PCTSP.ExecutableAssemblyV8
open Finset Model PointwiseV7 Interpolation
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {r : V} {c x : E → ℚ} {π β y : V → ℚ}

/-- Complete route and correctness certificates for any first-growth budget.
The route and all edge sets are computed, not chosen from an existential. -/
structure Output (g : Graph V E) (r : V) (c : E → ℚ) (π β : V → ℚ)
    (x : E → ℚ) (y : V → ℚ) where
  assembly : Assembly g r c π β
  route : ExecutableEulerV8.Route V E
  route_valid : ExecutableEulerV8.Valid g r route
  route_closed : ExecutableEulerV8.finish r route = r
  route_visits : ExecutableEulerV8.visits r route = assembly.W
  route_counts : ExecutableEulerV8.counts route = assembly.output
  bound : value c π assembly.W assembly.output ≤ 3/2 * cost c x + ∑ v,
    if v ∈ assembly.K then 4 * (1-y v) * β v
    else (1-y v / 4) * π v - 2 * y v * β v

/-- Assemble the actual second scan of the actual returned join. -/
def assembleActual {K T : Finset V} {B J : Finset E}
    (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun v => π v / 4))
    (rf : ExecutableGrowthV8.RecordedForest g K) (same : d.f = rf.f)
    (vs : List V) (hv : ∀ v, v ∈ vs) (hj : Join g T J) (hm : Minimal g T J) :
    Assembly g r c π β := by
  have sup : ∀ e, ind J e ≠ 0 → g.a e ∈ marks g K J ∧ g.b e ∈ marks g K J := by
    intro e he
    have h : e ∈ J := by by_contra hn; simp [ind,hn] at he
    exact ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h)),
      mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h))⟩
  let s := ExecutableGrowthV8.secondScan d rf same vs hv (ind J) (marks g K J) subset_union_left sup
  exact ⟨K,T,B,tree,d.second,J,s.W,s.F,s.head,s.scanned,s.rooted,hj,hm⟩

set_option maxHeartbeats 1500000 in
/-- Uniform computation from a supplied feasible LP point and a compact
linear join implementation; all growth, rescans, parity copy sets, rounding directions,
restoration, pruning and Euler decoding are actual deterministic functions. -/
def runBudgetWithPick (g : Graph V E) (r : V) (c : E → ℚ) (π β : V → ℚ)
    (x : E → ℚ) (y : V → ℚ)
    (linear : (B : Finset (Finset V)) → Finset V → (E → ℚ) → (E → ℚ) →
      Finset (AuxE (E := E) B)) (hlinear : CompactTwins.LinearRule g linear)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (hb : ∀ v, 0 ≤ β v) (p : Feasible g r x y) :
    Output g r c π β x y := by
  let f1 := ExecutableGrowthV8.full g {r} true c β es vs he hv conn (singleton_nonempty _) hc hb
  let first := ExecutableGrowthV8.firstTrace f1.2.finished f1.2.forest f1.2.same
  let K := first.K
  let T := first.T
  let B := first.B
  let tree := first.trace
  have hK : K.Nonempty := ⟨r,tree.root⟩
  let rs : ∀ t ∈ ExecutableSupplementV7.thresholdSet y,
      First.Rescan g tree.fam K (First.marks K y t) B := fun t ht =>
    tree.rescan (First.marks K y t) (filter_subset _ _)
      (mem_filter.mpr ⟨tree.root,by rw [p.hyr]; exact (ExecutableSupplementV7.thresholds_spec y p.hy0 p.hy1).1 t ht⟩)
  let u := ExecutableSupplementV7.supplementFromRescans tree rs vs es hn hv he
  have hsuple := ExecutableSupplementV7.supplementFromRescans_spec
    tree p.hx p.hy0 p.hy1 p.hyr p.hcut rs vs es hn hv he
  let z := fun e => x e / 2 + u e
  have hz : EJ.Feas g T z := supplement_feasible tree p u hsuple.1 hsuple.2.2.1
  let f2 := ExecutableGrowthV8.full g K false c (fun v => π v / 4)
    es vs he hv conn hK hc (fun v => div_nonneg (hp v) (by norm_num))
  let d := f2.2.finished
  let f := d.f
  let grow := d.second
  let U := grow.active
  let l := fun e => c e - Second.load g U grow.dur e
  have hU : U ⊆ f.fam := filter_subset _ _
  have hpos : ∀ S ∈ U, 0 < grow.dur S := fun _ h => (mem_filter.mp h).2
  have hq : ∀ S ∈ U, Disjoint S K := fun S h => grow.outside S (hU h) (hpos S h)
  have ht : ∀ S ∈ U, Disjoint T S := fun S h => ((hq S h).mono_right tree.terminals).symm
  have hw : ∀ S ∈ U, 0 ≤ grow.dur S := fun S h => (hpos S h).le
  have hl : ∀ e, 0 ≤ l e := by
    intro e
    unfold l U
    rw [grow.load_active]
    exact sub_nonneg.mpr (grow.feasible e)
  have hl0 : ∀ e ∈ f.D, l e = 0 := by
    intro e he
    unfold l U
    rw [grow.load_active,grow.tight e he,sub_self]
  let regions := f2.2.forest.regionList vs hv
  have hreg : regions.Nodup := f2.2.forest.regionList_nodup vs hv
  have hr : ∀ S ∈ U, S ∈ regions := by
    intro S h
    apply (f2.2.forest.regionList_mem vs hv S).mpr
    rw [← f2.2.same]
    exact hU h
  let pick := CompactDirections.pickDirection g T l U grow.dur
    linear
    (ExecutableRestoreV8.restorePick g f.D vs es regions)
    (ExecutablePruneV8.prune g vs es)
  have rule := ExecutableRestoreV8.history_direction_rule f
    hlinear hU hq ht hl0 hl hw
    vs es hv he regions hreg hr
  have success := ExecutableLoopV6.solve_spec rule ht hl hw hz
  match h : ExecutableLoopV6.solve g U pick z with
  | none => exact False.elim (by
      obtain ⟨n,J,eq,_⟩ := success
      change ExecutableLoopV6.solve g U pick z = some (n,J) at eq
      rw [h] at eq
      simp at eq)
  | some (n,J) =>
    have cert : Join g T J ∧ Minimal g T J ∧
        score g l U grow.dur J ≤ energy g l U grow.dur z := by
      obtain ⟨n',J',eq,_,hj,hm,hcost,_⟩ := success
      change ExecutableLoopV6.solve g U pick z = some (n',J') at eq
      rw [h] at eq
      have hh := Option.some.inj eq
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hh
      exact ⟨hj,hm,hcost⟩
    let a := assembleActual tree d f2.2.forest f2.2.same vs hv cert.1 cert.2.1
    have hbound := a.bound p u hsuple.1 hsuple.2.2.2 cert.2.2
    let route := ExecutableEulerV8.decode g es r a.output
    have hr := ExecutableEulerV8.decode_spec a.tour es he
    exact ⟨a,route,hr.1,hr.2.1,hr.2.2.2.1,hr.2.2.1,hbound⟩


/-- Uniform computation with the typed active-face solver. -/
def runBudget (g : Graph V E) (r : V) (c : E → ℚ) (π β : V → ℚ)
    (x : E → ℚ) (y : V → ℚ) (backend : CompactBackend g)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (hb : ∀ v, 0 ≤ β v) (p : Feasible g r x y) :
    Output g r c π β x y :=
  runBudgetWithPick g r c π β x y (linearPick g backend vs es hv he)
    (linearPick_spec g backend vs es hv he) vs es hn hv he conn hc hp hb p

end PCTSP.ExecutableAssemblyV8

namespace PCTSP.ExecutableAssemblyV8
open Finset Model PointwiseV7
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {r : V} {c x : E → ℚ} {π y : V → ℚ}

/-- Three-halves algorithm from a supplied feasible LP point. -/
def runThreeHalves (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (x : E → ℚ) (y : V → ℚ) (backend : CompactBackend g)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es)
    (conn : Connected g) (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (p : Feasible g r x y) :
    Output g r c π (fun v => 3 * π v / 8) x y :=
  runBudget g r c π _ x y backend vs es hn hv he conn hc hp
    (fun v => div_nonneg (mul_nonneg (by norm_num) (hp v)) (by norm_num)) p

theorem Output.threeHalves (out : Output g r c π (fun v => 3 * π v / 8) x y)
    (p : Feasible g r x y) (hp : ∀ v, 0 ≤ π v) :
    value c π out.assembly.W out.assembly.output ≤ 3/2 * lp c π y x := by
  refine out.bound.trans ?_
  rw [lp,mul_add,mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro v _
  have h := mul_nonneg (sub_nonneg.mpr (p.hy1 v)) (hp v)
  split <;> linarith only [h]

theorem Output.optimalComparator
    (out : Output g r c π (fun v => 3 * π v / 8) x y)
    (p : Feasible g r x y) (hp : ∀ v, 0 ≤ π v)
    (hmin : ∀ x' y', RealFeasible g r x' y' → (lp c π y x : ℝ) ≤ realLP c π y' x') :
    ∀ x' y', RealFeasible g r x' y' →
      (value c π out.assembly.W out.assembly.output : ℝ) ≤ 3/2 * realLP c π y' x' :=
  against_real_from_optimal hmin (out.threeHalves p hp)

end PCTSP.ExecutableAssemblyV8
