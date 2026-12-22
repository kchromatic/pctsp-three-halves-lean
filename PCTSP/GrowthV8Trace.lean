module

public import PCTSP.ExecutableGrowthV8
public import PCTSP.GrowthV8Prune
public import PCTSP.FinishScanV6

@[expose] public section

/-! Deterministic first and second trace construction from the retained
merge histories, including pruning. -/
namespace PCTSP.ExecutableGrowthV8
open Finset Growth Scan ExecutableSupplementV7
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q R K : Finset V} {flag : Bool} {c : E → ℚ} {β π : V → ℚ} {r : V}

theorem excludedTrace (d : Finished g Q flag c β) (hq : Q ⊆ R)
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



def terminalData {B : Finset E} {K : Finset V} (hs : ∀ e ∈ B, g.a e ∈ K ∧ g.b e ∈ K) :
    {T : Finset V // T ⊆ K ∧ ∀ S : Finset V, (B ∩ g.cut S).card % 2 = (T ∩ S).card % 2} := by
  let T := K.filter fun v => Contraction.n g B {v} % 2 = 1
  refine ⟨T,filter_subset _ _,Contraction.of_singletons ?_⟩
  intro v
  by_cases hv : v ∈ T
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hv)]
    exact (mem_filter.mp hv).2
  rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hv),card_empty]
  by_cases hk : v ∈ K
  · have hn : Contraction.n g B {v} % 2 ≠ 1 := fun h => hv (mem_filter.mpr ⟨hk,h⟩)
    omega
  · have hz : B ∩ g.cut {v} = ∅ := by
      ext e
      by_cases he : e ∈ B
      · have ha : g.a e ≠ v := fun h => hk (h ▸ (hs e he).1)
        have hb : g.b e ≠ v := fun h => hk (h ▸ (hs e he).2)
        simp [Graph.cut,ha,hb]
      · simp [he]
    simp [Contraction.n,hz]


/-- Extract the actual spanning history from the recorded final component. -/
def spanningData (d : Finished g {r} true c β) (rf : RecordedForest g {r})
    (same : d.f = rf.f) : HistoryData g {r} univ d.f.D d.f.fam := by
  have hp : rf.f.P = {univ} := same ▸ d.spanning rfl
  let h := rf.data univ (by rw [hp]; simp)
  have he : rf.f.Dof univ = d.f.D := by rw [same]; simp [Forest.D,hp]
  have hf : rf.f.famOf univ = d.f.fam := by rw [same]; simp [Forest.fam,hp]
  rw [← he, ← hf]
  exact h

theorem allLive (d : Finished g {r} true c β) : d.f.survivors {r} = univ := by
  simp [Forest.survivors,d.spanning rfl,Forest.live]

/-- The computed pruned tree, odd vertices and full growth trace. -/
structure FirstOutput (d : Finished g {r} true c β) where
  K : Finset V
  T : Finset V
  B : Finset E
  trace : First.Trace g r c β K T B
  rooted : Rooted g K {r} B

/-- Scan, prune, and form the first trace, including executable rescans
at all larger root sets. No externally supplied rescan function is needed. -/
def firstTrace (d : Finished g {r} true c β) (rf : RecordedForest g {r})
    (same : d.f = rf.f) : FirstOutput d := by
  let h := spanningData d rf same
  have hit : ¬ Disjoint (univ : Finset V) {r} := fun hh => disjoint_left.mp hh (mem_univ r) (mem_singleton_self _)
  let out := h.scan {r} (Subset.refl _) hit
  have eq : out.edges = d.f.D := scan_full h {r} (Subset.refl _) hit (by simp)
  have root : Rooted g (d.f.survivors {r}) {r} d.f.D := by
    rw [allLive d,← eq]
    exact out.result.rooted
  letI : DecidablePred d.inactiveSet := fun S =>
    inferInstanceAs (Decidable (S ∈ d.f.fam ∧ d.grow S < d.elapsed S))
  let pr := prune d.inactiveSet (historySets h) (fun S hs => (historySets_mem h S).mpr hs.1)
    (d.f.retains {r}) root
  let K := pr.val.1
  let B := pr.val.2
  have p := pr.property
  have pu : Pruned g univ {r} d.f.D d.inactiveSet K B := by rw [← allLive d]; exact p
  let t := terminalData p.rooted.supp
  let T := t.val
  have guard : Guard g d.f.fam {r} B out.head := out.result.guard.sub (by rw [eq]; exact p.edges)
  refine ⟨K,T,B,⟨d.f.fam,d.elapsed,d.grow,d.pay,out.head,d.equal,d.nonneg,d.short,d.load,
    fun e he => d.tight e (p.edges he),?_,d.positive,d.member,d.budget,?_,?_,
    p.marks (mem_singleton_self _),p.rooted.supp,t.property.1,t.property.2,guard.ends,guard.one,?_,?_,
    fun R hrk hr => rescanFromHistory h pu R hrk hr⟩,p.rooted⟩
  · intro S hs
    rw [d.paid _ hs]
    by_cases h : r ∈ S <;> simp [h]
  · exact fun v hv => (excludedTrace d (Subset.refl _) p v hv).1
  · intro S hs v hv h
    exact ((excludedTrace d (Subset.refl _) p v hv).2 S hs (ne_of_gt h)).symm
  · intro S hs hr
    exact guard.zero S hs (fun h => disjoint_left.mp h hr (mem_singleton_self _))
  · intro S hs hi hr hn
    exact p.boundary _ ⟨hs,hi⟩ (disjoint_singleton_right.mpr hr) (fun h => hn h.symm)

namespace RecordedForest
variable (rf : RecordedForest g Q)

/-- The order on vertices induces an explicit enumeration of the
current partition, with repeated owner entries removed. -/
def parts (vs : List V) : List (Finset V) := (vs.map rf.owner).dedup

omit [Fintype V] [Fintype E] in
theorem parts_nodup (vs : List V) : (rf.parts vs).Nodup := List.nodup_dedup _

omit [Fintype V] [Fintype E] in
theorem parts_mem (vs : List V) (hv : ∀ v, v ∈ vs) (A : Finset V) :
    A ∈ rf.parts vs ↔ A ∈ rf.f.P := by
  simp only [parts,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨v,_,rfl⟩
    exact rf.owner_mem _
  · intro hA
    obtain ⟨v,hvA⟩ := rf.f.nonempty A hA
    exact ⟨v,hv _,rf.f.unique _ (rf.owner_mem v) _ hA v (rf.owner_in _) hvA⟩

/-- Recursively enumerate all trees in a given list of final components. -/
def sets : (ps : List (Finset V)) → (∀ A ∈ ps, A ∈ rf.f.P) → List (Finset V)
  | [], _ => []
  | A :: tail, hp => historySets (rf.data A (hp _ List.mem_cons_self)) ++
      sets tail (fun S hs => hp S (List.mem_cons_of_mem _ hs))

omit [Fintype V] [Fintype E] in
theorem sets_mem (ps : List (Finset V)) (hp : ∀ A ∈ ps, A ∈ rf.f.P) (S : Finset V) :
    S ∈ rf.sets ps hp ↔ S ∈ ps.toFinset.biUnion rf.f.famOf := by
  induction ps with
  | nil => simp [sets]
  | cons A tail ih => simp [sets,historySets_mem,ih,List.toFinset_cons]

/-- A deduplicated enumeration of every recorded growth region. -/
def regionList (vs : List V) (hv : ∀ v, v ∈ vs) : List (Finset V) :=
  (rf.sets (rf.parts vs) (fun A h => (rf.parts_mem vs hv A).mp h)).dedup

omit [Fintype V] [Fintype E] in
theorem regionList_mem (vs : List V) (hv : ∀ v, v ∈ vs) (S : Finset V) :
    S ∈ rf.regionList vs hv ↔ S ∈ rf.f.fam := by
  have he : (rf.parts vs).toFinset = rf.f.P := by ext A; simp [parts_mem rf vs hv]
  simp [regionList,sets_mem,Forest.fam,he]

omit [Fintype V] [Fintype E] in
theorem regionList_nodup (vs : List V) (hv : ∀ v, v ∈ vs) :
    (rf.regionList vs hv).Nodup := List.nodup_dedup _

/-- Compute one component scan; a rootless final component is omitted. -/
def scanPart (R : Finset V) (hq : Q ⊆ R) (A : Finset V) (hA : A ∈ rf.f.P) :
    ScanOutput g (rf.f.famOf A) (Forest.live R A) R (rf.f.Dof A) := by
  if d : Disjoint A R then
    rw [Forest.live,if_pos d]
    refine ⟨∅,g.a,empty_subset _,⟨by simp,by simp⟩,⟨by simp,?_,?_⟩⟩
    · intro S hs e k he; simp [Enters] at he
    · intro S hs e he; simp [Enters] at he
  else
    rw [Forest.live,if_neg d]
    exact (rf.data A hA).scan R hq d

/-- Combine disjoint component scans over an explicit list of parts. -/
def scanParts (R : Finset V) (hq : Q ⊆ R) (ps : List (Finset V))
    (hn : ps.Nodup) (hp : ∀ A ∈ ps, A ∈ rf.f.P) :
    ScanOutput g (ps.toFinset.biUnion rf.f.famOf) (ps.toFinset.biUnion (Forest.live R)) R
      (ps.toFinset.biUnion rf.f.Dof) :=
  match ps with
  | [] => by
    simp only [List.toFinset_nil,biUnion_empty]
    exact ⟨∅,g.a,Subset.refl _,⟨by simp,by simp⟩,⟨by simp,by simp,by simp⟩⟩
  | A :: tail => by
    have hA := hp A List.mem_cons_self
    have hps : ∀ B ∈ tail, B ∈ rf.f.P := fun B hb => hp B (List.mem_cons_of_mem _ hb)
    have hna := (List.nodup_cons.mp hn).1
    let l := rf.scanPart R hq A hA
    let q := scanParts R hq tail (List.nodup_cons.mp hn).2 hps
    have d : Disjoint A (tail.toFinset.biUnion id) := by
      refine disjoint_left.mpr fun v hv hv' => ?_
      obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv'
      have he := rf.f.unique _ hA _ (hps B (List.mem_toFinset.mp hB)) v hv hvB
      exact hna (he.symm ▸ (List.mem_toFinset.mp hB))
    have right : tail.toFinset.biUnion (Forest.live R) ⊆ tail.toFinset.biUnion id := by
      intro v hv
      obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨B,hB,Forest.live_sub _ _ hvB⟩
    have all (S) (hs : S ∈ tail.toFinset.biUnion rf.f.famOf) : S ⊆ tail.toFinset.biUnion id := by
      obtain ⟨B,hB,hs⟩ := mem_biUnion.mp hs
      exact fun _ hv => mem_biUnion.mpr ⟨B,hB,(rf.f.hist B (hps B (List.mem_toFinset.mp hB))).sub S hs hv⟩
    have h := computed_pair l.result q.result d (Forest.live_sub _ _) right (rf.f.hist A hA).sub all
    simp only [List.toFinset_cons,biUnion_insert]
    exact ⟨l.edges ∪ q.edges,fun e => if e ∈ l.edges then l.head e else q.head e,
      union_subset_union l.sub q.sub,h⟩

/-- The full forest scan, computed from the owner map and retained data. -/
def scanAll (R : Finset V) (hq : Q ⊆ R) (vs : List V) (hv : ∀ v, v ∈ vs) :
    ScanOutput g rf.f.fam (rf.f.survivors R) R rf.f.D := by
  let ps := rf.parts vs
  have he : ps.toFinset = rf.f.P := by ext A; simp [ps,parts_mem rf vs hv]
  unfold Forest.fam Forest.survivors Forest.D
  rw [← he]
  exact rf.scanParts R hq ps (rf.parts_nodup vs) (fun A h => (rf.parts_mem vs hv A).mp h)

end RecordedForest

/-- Computed second scan output and its certificate. -/
structure SecondOutput (d : Finished g K false c (fun v => π v / 4)) (J : E → ℚ) (R : Finset V) where
  W : Finset V
  F : Finset E
  head : E → V
  scanned : Second.Scanned d.second J R W F head
  rooted : Rooted g W R F

/-- Compute the forest scan and deterministic pruning for the second
growth at a prescribed root set. -/
def secondScan (d : Finished g K false c (fun v => π v / 4)) (rf : RecordedForest g K)
    (same : d.f = rf.f) (vs : List V) (hv : ∀ v, v ∈ vs)
    (J : E → ℚ) (R : Finset V) (hk : K ⊆ R)
    (ends : ∀ e, J e ≠ 0 → g.a e ∈ R ∧ g.b e ∈ R) : SecondOutput d J R := by
  let out : ScanOutput g d.f.fam (d.f.survivors R) R d.f.D := by
    rw [same]
    exact rf.scanAll R hk vs hv
  letI : DecidablePred d.inactiveSet := fun S =>
    inferInstanceAs (Decidable (S ∈ d.f.fam ∧ d.grow S < d.elapsed S))
  have covers (S) (hs : d.inactiveSet S) : S ∈ rf.regionList vs hv :=
    (rf.regionList_mem vs hv S).mpr (by rw [← same]; exact hs.1)
  let pr := prune d.inactiveSet (rf.regionList vs hv) covers (d.f.retains R) out.result.rooted
  have p := pr.property
  have guard := out.result.guard.sub p.edges
  refine ⟨pr.val.1,pr.val.2,out.head,?_,p.rooted⟩
  refine ⟨hk,ends,p.marks,Subset.trans p.edges out.sub,guard.ends,?_,guard.one,guard.zero,
    fun S hs hi => p.boundary S ⟨hs,hi⟩,?_,?_⟩
  · intro e he
    rcases guard.ends e he with ha|hb
    · rw [ha]; exact (p.rooted.supp e he).1
    · rw [hb]; exact (p.rooted.supp e he).2
  · exact fun v hv => (excludedTrace d hk p v hv).1
  · exact fun S hs v hv => (excludedTrace d hk p v hv).2 S hs

end PCTSP.ExecutableGrowthV8
