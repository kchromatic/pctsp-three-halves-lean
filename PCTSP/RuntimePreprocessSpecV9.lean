module

public import PCTSP.RuntimePreprocessV9
public import PCTSP.RuntimeGrowthTapeSpecV9
public import PCTSP.RuntimeRootPruneBridgeV9
public import PCTSP.RuntimeScanBridgeV9

@[expose] public section

namespace PCTSP.RuntimePreprocess
open Finset Growth WTAP.Frontier.Flow RuntimeGraphOps
open Growth.Finished (excluded spanning_history all_live rescan)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

theorem rawNet_netPack (p : Input) (h : RuntimeInputV9.Valid p) :
    RuntimeInputV9.rawNet p = netPack (RuntimeInputV9.typedGraph p h)
      (Equiv.refl _) (Equiv.refl _) := by
  unfold RuntimeInputV9.rawNet netPack
  congr 1
  apply List.ext_getElem
  · simp [RuntimeInputV9.m]
  · intro i hi hj
    simp [RuntimeInputV9.typedGraph]
    rfl

theorem rootMask_mask (p : Input) (h : RuntimeInputV9.Valid p) :
    RuntimeInputV9.rootMask p = mask (Equiv.refl _) {RuntimeInputV9.typedRoot p h} := by
  rw [RuntimeInputV9.rootMask_eq p h]
  simp [mask]

section Packed
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)
    {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}

theorem terminals_mask (g : Graph V E) (K : Finset V) (B : Finset E) :
    terminals (netPack g v e) (mask v K) (mask e B) =
      mask v (K.filter fun a => Contraction.n g B {a} % 2 = 1) := by
  unfold terminals
  rw [netPack_n]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨a,rfl⟩ := v.surjective i
  rw [mask_get,singletonMask_mask,cutMask_mask,maskAnd_mask,maskCount_mask]
  apply Bool.eq_iff_iff.mpr
  simp [Contraction.n]
  exact (Finset.mem_filter (s := K) (p := fun b => (B ∩ g.cut {b}).card % 2 = 1)).symm

variable (s : Run g Q flag c β) (rs : List (Finset V)) (hs : List Merge) (done : Bool)
local notation "st" => RuntimeGrowthTape.packState v s rs hs done

def activeList : List (Finset V) := rs.filter fun C => decide (0 < s.p.grow C)
def frozenList : List (Finset V) := rs.filter fun C => decide (s.p.grow C < s.p.elapsed C)
def partsList : List (Finset V) := rs.filter fun C => decide (C ∈ s.f.P)

theorem activeRows_pack : activeRows st = (activeList s rs).map (RuntimeGrowthTape.packRow v s) := by
  simp [activeRows,activeList,RuntimeGrowthTape.rows,RuntimeGrowthTape.packState,
    RuntimeGrowthTape.packRow,RuntimeGrowthTape.grow,List.filter_map,Function.comp_def]
  rfl

theorem regions_pack : regions st = (activeList s rs).map (mask v) := by
  rw [regions,activeRows_pack]
  simp [RuntimeGrowthTape.region,RuntimeGrowthTape.packRow,List.map_map,Function.comp_def]

theorem durations_pack : durations st = (activeList s rs).map s.p.grow := by
  rw [durations,activeRows_pack]
  simp [RuntimeGrowthTape.grow,RuntimeGrowthTape.packRow,List.map_map,Function.comp_def]

theorem frozen_pack : frozen st = (frozenList s rs).map (mask v) := by
  simp [frozen,frozenList,RuntimeGrowthTape.rows,RuntimeGrowthTape.packState,
    RuntimeGrowthTape.packRow,RuntimeGrowthTape.region,RuntimeGrowthTape.grow,
    RuntimeGrowthTape.elapsed,List.filter_map,List.map_map,Function.comp_def]
  rfl

theorem parts_pack : parts st = (partsList s rs).map (mask v) := by
  simp [parts,partsList,RuntimeGrowthTape.rows,RuntimeGrowthTape.packState,
    RuntimeGrowthTape.packRow,RuntimeGrowthTape.region,RuntimeGrowthTape.live,
    List.filter_map,List.map_map,Function.comp_def]

theorem activeList_mem (hr : rs.toFinset = s.f.fam) (C : Finset V) :
    C ∈ activeList s rs ↔ C ∈ s.f.fam ∧ 0 < s.p.grow C := by
  simp [activeList,← hr,List.mem_filter]

theorem frozenList_mem (hr : rs.toFinset = s.f.fam) (C : Finset V) :
    C ∈ frozenList s rs ↔ C ∈ s.f.fam ∧ s.p.grow C < s.p.elapsed C := by
  simp [frozenList,← hr,List.mem_filter]

theorem partsList_mem (hr : rs.toFinset = s.f.fam) (C : Finset V) :
    C ∈ partsList s rs ↔ C ∈ s.f.P := by
  simp only [partsList,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro hC
    exact ⟨List.mem_toFinset.mp (hr.symm ▸ s.f.top hC),hC⟩

theorem activeList_nodup (hn : rs.Nodup) : (activeList s rs).Nodup :=
  hn.filter _

theorem forestMask_pack
    (hh : ∀ a : E, (∃ h ∈ hs, h.2 = (e a).val) ↔ a ∈ s.f.D) :
    forestMask (netPack g v e) st = mask e s.f.D := by
  unfold forestMask
  rw [netPack_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨a,rfl⟩ := e.surjective i
  apply Bool.eq_iff_iff.mpr
  simp [RuntimeGrowthTape.log,RuntimeGrowthTape.packState,List.any_eq_true,hh]

theorem reduced_pack (hr : rs.toFinset = s.f.fam) (hn : rs.Nodup) :
    reduced (RuntimeGrowthTape.packInput v e g Q flag c β) st =
      values e (fun a => c a - s.p.load g a) := by
  unfold reduced RuntimeGrowthTape.m RuntimeGrowthTape.packInput
  rw [netPack_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨a,rfl⟩ := e.surjective i
  rw [values_get]
  change c a - RuntimeGrowthTape.load (RuntimeGrowthTape.packCurrent v e s rs hs done) (e a).val = _
  rw [RuntimeGrowthTape.load_pack v e s rs hs done hr hn]
  simp

end Packed

section FirstTrace
open Scan Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {r : V} {c : E → ℚ} {β : V → ℚ} {K : Finset V} {B : Finset E}

/-- The actual raw root-prune output need not be the same pruning order as
the original executable proof. The full accounting trace follows from its
certified Pruned property, for exactly that tree and its odd terminals. -/
theorem firstTrace_of_pruned_full (d : Finished g {r} true c β)
    (pr : Pruned g univ {r} d.f.D d.inactiveSet K B) :
    ∃ a : First.Trace g r c β K
      (K.filter fun a => Contraction.n g B {a} % 2 = 1) B,
      a.fam = d.f.fam ∧ a.elapsed = d.elapsed ∧ a.grow = d.grow ∧ a.pay = d.pay := by
  have p : Pruned g (d.f.survivors {r}) {r} d.f.D d.inactiveSet K B := by rw [all_live d]; exact pr
  have hit : ¬ Disjoint (univ : Finset V) {r} := fun h =>
    disjoint_left.mp h (mem_univ r) (mem_singleton_self _)
  obtain ⟨L,_,u,q,all⟩ := (spanning_history d).scan {r} (Subset.refl _) hit
  have eq := all (by simp)
  subst L
  let t := ExecutableGrowthV8.terminalData p.rooted.supp
  have guard := q.guard.sub p.edges
  change ∃ a : First.Trace g r c β K t.val B,
    a.fam = d.f.fam ∧ a.elapsed = d.elapsed ∧ a.grow = d.grow ∧ a.pay = d.pay
  refine ⟨⟨d.f.fam,d.elapsed,d.grow,d.pay,u,d.equal,d.nonneg,d.short,d.load,
    fun e he => d.tight e (p.edges he),?_,d.positive,d.member,d.budget,?_,?_,
    p.marks (mem_singleton_self _),p.rooted.supp,t.property.1,t.property.2,guard.ends,guard.one,?_,?_,
    fun R hrk hr => Classical.choice (rescan d p R hrk hr)⟩,rfl,rfl,rfl,rfl⟩
  · intro S hs
    rw [d.paid _ hs]
    by_cases h : r ∈ S <;> simp [h]
  · exact fun a ha => (excluded d (Subset.refl _) p a ha).1
  · intro S hs a ha h
    exact ((excluded d (Subset.refl _) p a ha).2 S hs (ne_of_gt h)).symm
  · intro S hs hr
    exact guard.zero S hs (fun h => disjoint_left.mp h hr (mem_singleton_self _))
  · intro S hs hi hr hn
    exact p.boundary _ ⟨hs,hi⟩ (disjoint_singleton_right.mpr hr) (fun h => hn h.symm)

theorem firstTrace_of_pruned (d : Finished g {r} true c β)
    (pr : Pruned g univ {r} d.f.D d.inactiveSet K B) :
    Nonempty (First.Trace g r c β K
      (K.filter fun a => Contraction.n g B {a} % 2 = 1) B) := by
  obtain ⟨a,_⟩ := firstTrace_of_pruned_full d pr
  exact ⟨a⟩

end FirstTrace

section InputPack
variable (p : Input) (h : RuntimeInputV9.Valid p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "c" => RuntimeInputV9.typedCost p
local notation "π" => RuntimeInputV9.typedPrize p
local notation "v" => Equiv.refl (Fin (RuntimeInputV9.n p))
local notation "e" => Equiv.refl (Fin (RuntimeInputV9.m p))

theorem firstInput_pack (β : Fin (RuntimeInputV9.n p) → ℚ) :
    firstInput p (List.ofFn β) = RuntimeGrowthTape.packInput v e g {r} true c β := by
  rw [firstInput,rawNet_netPack p h,rootMask_mask p h,RuntimeInputV9.costs_eq p h]
  rfl

theorem secondInput_pack (K : Finset (Fin (RuntimeInputV9.n p))) :
    secondInput p (mask v K) =
      RuntimeGrowthTape.packInput v e g K false c (fun a => π a/4) := by
  rw [secondInput,rawNet_netPack p h,RuntimeInputV9.costs_eq p h,RuntimeInputV9.budget2_eq p h]
  rfl

theorem firstPrune_input_eq (s : GrowthState) :
    firstPrune p s = RuntimeRootPrune.prune
      (((netPack g v e,mask v {r}),frozen s),
        (fullMask (RuntimeInputV9.n p),forestMask (netPack g v e) s)) := by
  rw [firstPrune,rawNet_netPack p h,rootMask_mask p h]

end InputPack

section FirstPrune
open Scan
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)
    {g : Graph V E} {r : V} {c : E → ℚ} {β : V → ℚ}
    (s : Run g {r} true c β) (d : Finished g {r} true c β)
    (rs : List (Finset V)) (hs : List Merge) (done : Bool)
local notation "st" => RuntimeGrowthTape.packState v s rs hs done

/-- Prune the actual packed spanning-tree state. The trace uses exactly the
tree and terminals returned by the pruning computation. -/
theorem firstPrune_correct (hr : rs.toFinset = s.f.fam)
    (hf : d.f = s.f) (hg : d.grow = s.p.grow) (he : d.elapsed = s.p.elapsed)
    (hd : ∀ a : E, (∃ h ∈ hs, h.2 = (e a).val) ↔ a ∈ s.f.D) :
    ∃ (K : Finset V) (B : Finset E), RuntimeRootPrune.prune
        (((netPack g v e,mask v {r}),frozen st),(fullMask N,forestMask (netPack g v e) st)) =
        (mask v K,mask e B) ∧
      Pruned g univ {r} d.f.D d.inactiveSet K B ∧
      Nonempty (First.Trace g r c β K
        (K.filter fun a => Contraction.n g B {a} % 2 = 1) B) := by
  have hit : ¬ Disjoint (univ : Finset V) {r} := fun h =>
    disjoint_left.mp h (mem_univ r) (mem_singleton_self _)
  have root : Rooted g univ {r} d.f.D := by
    obtain ⟨L,_,u,q,all⟩ := (spanning_history d).scan {r} (Subset.refl _) hit
    have eq := all (by simp)
    rw [← eq]
    exact q.rooted
  have cover (S : Finset V) : S ∈ frozenList s rs ↔ d.inactiveSet S := by
    rw [frozenList_mem s rs hr,Finished.inactiveSet,hf,hg,he]
  obtain ⟨K,B,hpr,cert⟩ := RuntimeRootPrune.prune_valid g v e {r}
    (frozenList s rs) d.inactiveSet cover (subset_univ _) root
  refine ⟨K,B,?_,cert,firstTrace_of_pruned d cert⟩
  rw [frozen_pack,forestMask_pack v e s rs hs done hd,fullMask_mask v,← hf]
  exact hpr

end FirstPrune

section Second
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)
    {g : Graph V E} {K : Finset V} {c : E → ℚ} {π : V → ℚ}
variable (s : Run g K false c (fun a => π a/4)) (d : Finished g K false c (fun a => π a/4))
    (rs : List (Finset V)) (hs : List Merge) (done : Bool)
local notation "st" => RuntimeGrowthTape.packState v s rs hs done

theorem second_active_mem (hr : rs.toFinset = s.f.fam) (hf : d.f = s.f)
    (hg : d.grow = s.p.grow) (C : Finset V) :
    C ∈ activeList s rs ↔ C ∈ d.second.active := by
  rw [activeList_mem s rs hr]
  simp [Second.Growth.active,Finished.second,hf,hg]

theorem second_durations (hg : d.grow = s.p.grow) :
    durations st = (activeList s rs).map d.second.dur := by
  rw [durations_pack]
  simp [Finished.second,hg]

theorem second_reduced (hr : rs.toFinset = s.f.fam) (hn : rs.Nodup)
    (hf : d.f = s.f) (hg : d.grow = s.p.grow) :
    reduced (RuntimeGrowthTape.packInput v e g K false c (fun a => π a/4)) st =
      values e (fun a => c a - Second.load g d.second.active d.second.dur a) := by
  rw [reduced_pack v e s rs hs done hr hn]
  congr 1
  funext a
  rw [d.second.load_active,Finished.second]
  simp [hf,hg,Second.load]
  exact (s.load_fam a).symm

theorem second_frozen_mem (hr : rs.toFinset = s.f.fam) (hf : d.f = s.f)
    (hg : d.grow = s.p.grow) (he : d.elapsed = s.p.elapsed) (C : Finset V) :
    C ∈ frozenList s rs ↔ d.inactiveSet C := by
  rw [frozenList_mem s rs hr,Finished.inactiveSet,hf,hg,he]

theorem second_parts_mem (hr : rs.toFinset = s.f.fam) (hf : d.f = s.f) (C : Finset V) :
    C ∈ partsList s rs ↔ C ∈ d.f.P := by
  rw [partsList_mem s rs hr,hf]

end Second
#print axioms firstPrune_correct
#print axioms second_reduced
#print axioms firstTrace_of_pruned
#print axioms reduced_pack
#print axioms terminals_mask
end PCTSP.RuntimePreprocess
