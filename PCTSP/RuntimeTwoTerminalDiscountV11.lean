module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeTwoTerminalCoreV11
public import PCTSP.RuntimeDirectionSpecV9
public import PCTSP.RuntimeZeroForestSpecV10

@[expose] public section

/-! A native exact optimizer for the two-terminal discounted join problem:
contract maximal free blocks, find a shortest path using the existing
bounded Bellman-Ford routine, prune odd-cut cover, and lift through a
compatible zero forest.  No separation-to-optimization oracle. -/
namespace PCTSP.RuntimeTwoTerminalDiscountV11
open Finset Model RuntimeGraphOps
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 1500000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
abbrev Data := RuntimeCompactTape.Input × (ℕ × ℕ)
abbrev dataEnc := encProd RuntimeCompactTape.inputEnc (encProd encUnary encUnary)

def tops (xs : List Mask) : List Mask := xs.filter (RuntimeDirection.maximal xs)

theorem tops_time : ComputableInPolyTime tops (encList maskEnc) (encList maskEnc) :=
  filterWithInput (test := RuntimeDirection.maximal) id' RuntimeDirection.maximal_time

def maximalData (p : Data) : Data := ((p.1.1,(tops p.1.2.1,p.1.2.2)),p.2)

theorem maximalData_time : ComputableInPolyTime maximalData dataEnc dataEnc := by
  let p := id' (encIn := dataEnc)
  exact (p.fst'.fst'.prod ((tops_time.comp p.fst'.snd'.fst').prod p.fst'.snd'.snd')).prod p.snd'

def size (p : Data) := RuntimeCompactTape.n p.1 + 2 * RuntimeCompactTape.b p.1

def quotientEnds (p : Data) (i : ℕ) : ℕ × ℕ :=
  let ab := (record p.1.1.1 i).1
  (RuntimeCompactTape.port p.1 ab.1 false,RuntimeCompactTape.port p.1 ab.2 false)

def compile (p : Data) : RuntimeInputV9.Input :=
  ((size p,(List.range (RuntimeCompactTape.m p.1)).map (quotientEnds p)),
    (p.2.1,(p.1.2.2.1,List.replicate (size p) 0)))

def terminalMask (p : Data) : Mask :=
  p.1.1.2 ++ List.replicate (2 * RuntimeCompactTape.b p.1) false

def projected (p : Data) : Mask :=
  let a := compile p
  let q := (RuntimeMetricInput.shortestRoute (a,p.2)).getD []
  RuntimePrune.prune ((RuntimeInputV9.rawNet a,terminalMask p),
    RuntimeTwoTerminalCoreV11.routeMask q (RuntimeInputV9.m a))

def forestInput (p : Data) : RuntimeZeroForest.Input :=
  (p.1.1.1,(p.1.2.1,p.1.2.2.1))

def optimize (p : Data) : Mask :=
  let a := maximalData p
  RuntimeRestore.restorePrune ((((p.1.1.1,RuntimeZeroForest.build (forestInput p)),
    (a.1.2.1,projected a)),p.1.1.2))

theorem size_time : ComputableInPolyTime size dataEnc encUnary :=
  unary_add' (RuntimeCompactTape.n_time.comp (fst _ _))
    (unary_mul' (const 2) (RuntimeCompactTape.b_time.comp (fst _ _)))

theorem quotientEnds_time : ComputableInPolyTime
    (fun z : Data × ℕ => quotientEnds z.1 z.2)
    (encProd dataEnc encUnary) (encProd encUnary encUnary) := by
  let z := id' (encIn := encProd dataEnc encUnary)
  let p := z.fst'.fst'
  have ab := (record_time.comp (p.fst'.fst'.prod z.snd')).fst'
  exact (RuntimeCompactTape.port_time.comp ((p.prod ab.fst').prod (const false))).prod
    (RuntimeCompactTape.port_time.comp ((p.prod ab.snd').prod (const false)))

theorem compile_time : ComputableInPolyTime compile dataEnc RuntimeInputV9.inputEnc := by
  let p := id' (encIn := dataEnc)
  have ep := listTabulate (RuntimeCompactTape.m_time.comp p.fst') quotientEnds_time
  have zs := listTabulate (g := fun (_ : Data) (_ : ℕ) => (0:ℚ)) size_time (const (encOut := encRat) 0)
  apply ((size_time.prod ep).prod (p.snd'.fst'.prod (p.fst'.snd'.snd'.fst'.prod zs))).of_enc_eq
  intro p
  simp [compile,List.map_const']

theorem terminalMask_time : ComputableInPolyTime terminalMask dataEnc maskEnc := by
  let p := id' (encIn := dataEnc)
  have zs := listTabulate (g := fun (_ : Data) (_ : ℕ) => false)
    (unary_mul' (const 2) (RuntimeCompactTape.b_time.comp p.fst')) (const (encOut := encBool) false)
  apply ((listAppend encBool).comp (p.fst'.fst'.snd'.prod zs)).of_enc_eq
  intro p
  simp [terminalMask,List.map_const']

theorem projected_time : ComputableInPolyTime projected dataEnc maskEnc := by
  let p := id' (encIn := dataEnc)
  have q := optionGetDWithInput (RuntimeMetricInput.shortestRoute_time.comp
    (compile_time.prod p.snd')) (const [])
  have route := RuntimeTwoTerminalCoreV11.routeMask_time.comp
    (q.prod (RuntimeInputV9.m_time.comp compile_time))
  exact RuntimePrune.prune_time.comp (((RuntimeInputV9.rawNet_time.comp compile_time).prod terminalMask_time).prod route)

theorem forestInput_time : ComputableInPolyTime forestInput dataEnc RuntimeZeroForest.inputEnc := by
  let p := id' (encIn := dataEnc)
  exact p.fst'.fst'.fst'.prod (p.fst'.snd'.fst'.prod p.fst'.snd'.snd'.fst')

theorem optimize_time : ComputableInPolyTime optimize dataEnc maskEnc := by
  let p := id' (encIn := dataEnc)
  have D := RuntimeZeroForest.build_time.comp forestInput_time
  have Q := projected_time.comp maximalData_time
  exact RuntimeRestore.restorePrune_time.comp
    (((p.fst'.fst'.fst'.prod D).prod (maximalData_time.fst'.snd'.fst'.prod Q)).prod p.fst'.fst'.snd')

section Packed
variable {V E : Type} {nv ne : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (s t : V) (regions : List (Finset V)) (l : E → ℚ)



def pack : Data := (RuntimeCompactTape.pack g (insert s (singleton t)) v k regions l 0,((v s).val,(v t).val))
local notation "p" => pack g v k s t regions l
def maxList := regions.filter (· ∈ TwinStep.tops (regions.toFinset))

theorem tops_pack : tops (regions.map (mask v)) = (maxList regions).map (mask v) := by
  unfold tops maxList
  rw [RuntimeDirection.filter_pack_eq _ _ _
    (RuntimeDirection.maximal_mask v regions)]
  congr 1
  apply List.filter_congr
  intro A hA
  simp [TwinStep.tops,List.mem_toFinset,hA]

theorem maxList_set : (maxList regions).toFinset = TwinStep.tops (regions.toFinset) := by
  ext A
  simp only [maxList,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (mem_filter.mp h).1,h⟩⟩

theorem maximalData_pack :
    maximalData p = pack g v k s t (maxList regions) l := by
  simp [maximalData,pack,RuntimeCompactTape.pack,tops_pack v regions]

variable (hn : regions.Nodup) (hB : Contraction.Blocks (regions.toFinset))
local notation "CP" => compile p
local notation "N" => RuntimeInputV9.n CP
local notation "M" => RuntimeInputV9.m CP

lemma compile_n : N = nv + 2 * regions.length := by
  simp [RuntimeInputV9.n,compile,size,pack]
lemma compile_m : M = ne := by
  simp [RuntimeInputV9.m,compile,pack]
def edgeLab : E ≃ Fin M := k.trans (finCongr (compile_m g v k s t regions l).symm)

include hn hB in
theorem port_lt (u : V) : RuntimeCompactTape.port p.1 (v u).val false < N := by
  rw [compile_n]
  change RuntimeCompactTape.port (RuntimeCompactTape.pack g {s,t} v k regions l 0) (v u).val false < _
  rw [RuntimeCompactTape.port_correct g (insert s (singleton t)) v k regions l 0 hn hB]
  exact RuntimeCompactTape.portVal_lt v regions hB ⟨_, CompactTwins.port_mem (regions.toFinset) u false⟩

def vertexLab (u : V) : Fin N :=
  ⟨RuntimeCompactTape.port p.1 (v u).val false,port_lt g v k s t regions l hn hB u⟩

theorem vertexLab_same (u z : V) :
    vertexLab g v k s t regions l hn hB u = vertexLab g v k s t regions l hn hB z ↔
      Contraction.block (regions.toFinset) u = Contraction.block (regions.toFinset) z := by
  rw [← Fin.val_inj]
  exact RuntimeCompactTape.port_same_iff g (insert s (singleton t)) v k regions l 0 hn hB u z

theorem endpoint (e : E) :
    quotientEnds p (k e).val =
        ((vertexLab g v k s t regions l hn hB (g.a e)).val,
         (vertexLab g v k s t regions l hn hB (g.b e)).val) := by
  simp [quotientEnds,pack,vertexLab]

include hn hB in
theorem compile_valid (hl : ∀ e, 0 ≤ l e) : RuntimeInputV9.Valid CP := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [compile_n]
    change (v s).val < _
    have := (v s).isLt
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hi' : i < ne := by simpa [pack] using hi
    let e := k.symm ⟨i,hi'⟩
    have h : (k e).val = i := by simp [e]
    rw [← h,endpoint g v k s t regions l hn hB e]
    exact ⟨(vertexLab g v k s t regions l hn hB (g.a e)).isLt,
      (vertexLab g v k s t regions l hn hB (g.b e)).isLt⟩
  · rw [compile_m]
    simp [RuntimeInputV9.costs,compile,pack,RuntimeCompactTape.pack,RuntimeActiveData.costList]
  · simp [RuntimeInputV9.prizes,RuntimeInputV9.n,compile]
  · intro x hx
    simp [RuntimeInputV9.costs,compile,pack,RuntimeCompactTape.pack,RuntimeActiveData.costList,List.mem_ofFn] at hx
    obtain ⟨e,rfl⟩ := hx
    exact hl _
  · intro x hx
    have he : x = 0 := (List.mem_replicate.mp hx).2
    exact he.ge

variable (ha : RuntimeInputV9.Valid (compile (pack g v k s t regions l)))
local notation "G" => RuntimeInputV9.typedGraph CP ha
local notation "f" => vertexLab g v k s t regions l hn hB
local notation "j" => edgeLab g v k s t regions l

include hn hB ha in
theorem label_end_a (e : E) : (G).a (j e) = f (g.a e) := by
  apply Fin.ext
  have hh := RuntimeMetricInput.ends_eq CP ha (j e)
  have hidx : (j e).val = (k e).val := rfl
  change _ = _
  have hha := congrArg Prod.fst hh
  change (RuntimeInputV9.ends CP (j e).val).1 = ((G).a (j e)).val at hha
  rw [← hha,hidx]
  unfold RuntimeInputV9.ends compile
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simpa [pack] using (k e).isLt),List.getElem_map,List.getElem_range]
  exact congrArg Prod.fst (endpoint g v k s t regions l hn hB e)
include hn hB ha in
theorem label_end_b (e : E) : (G).b (j e) = f (g.b e) := by
  apply Fin.ext
  have hh := RuntimeMetricInput.ends_eq CP ha (j e)
  have hidx : (j e).val = (k e).val := rfl
  have hhb := congrArg Prod.snd hh
  change (RuntimeInputV9.ends CP (j e).val).2 = ((G).b (j e)).val at hhb
  rw [← hhb,hidx]
  unfold RuntimeInputV9.ends compile
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simpa [pack] using (k e).isLt),List.getElem_map,List.getElem_range]
  exact congrArg Prod.snd (endpoint g v k s t regions l hn hB e)

theorem label_cost (e : E) : RuntimeInputV9.typedCost CP (j e) = l e := by
  unfold RuntimeInputV9.typedCost RuntimeInputV9.costs compile
  change p.1.2.2.1.getD (k e).val 0 = l e
  exact RuntimeCompactTape.cost_pack g (insert s (singleton t)) v k regions l 0 e


def pull (R : Finset (Fin N)) : Finset V := univ.filter (fun u => f u ∈ R)

include hn hB ha in
theorem cut_map (R : Finset (Fin N)) :
    (g.cut (pull g v k s t regions l hn hB R)).map (j).toEmbedding = (G).cut R := by
  ext e
  obtain ⟨e,rfl⟩ := (j).surjective e
  simp [Graph.cut,pull,label_end_a g v k s t regions l hn hB ha,
    label_end_b g v k s t regions l hn hB ha]

variable (hst : s ≠ t) (ht : ∀ C ∈ (regions.toFinset), Disjoint (insert s (singleton t)) C)
include ht in
theorem terminal_free_s : Contraction.Uncovered (regions.toFinset) s :=
  fun C hc => disjoint_left.mp (ht C hc) (by simp)
include ht in
theorem terminal_free_t : Contraction.Uncovered (regions.toFinset) t :=
  fun C hc => disjoint_left.mp (ht C hc) (by simp)
include ht in
theorem s_label_val : (f s).val = (v s).val :=
  RuntimeCompactTape.port_none g (insert s (singleton t)) v k regions l 0 s false (terminal_free_s s t regions ht)
include ht in
theorem t_label_val : (f t).val = (v t).val :=
  RuntimeCompactTape.port_none g (insert s (singleton t)) v k regions l 0 t false (terminal_free_t s t regions ht)
include hst ht in
theorem labels_ne : f s ≠ f t := by
  intro h
  apply hst
  apply v.injective
  apply Fin.ext
  rw [← s_label_val g v k s t regions l hn hB ht,← t_label_val g v k s t regions l hn hB ht,h]

include hst ht in
theorem pull_card (R : Finset (Fin N)) :
    ({f s,f t} ∩ R).card = ((insert s (singleton t)) ∩ pull g v k s t regions l hn hB R).card := by
  have hne := labels_ne g v k s t regions l hn hB hst ht
  by_cases hs : f s ∈ R <;> by_cases ht : f t ∈ R
  all_goals
    have hs' : s ∈ pull g v k s t regions l hn hB R ↔ f s ∈ R := by simp [pull]
    have ht' : t ∈ pull g v k s t regions l hn hB R ↔ f t ∈ R := by simp [pull]
    simp [Finset.insert_inter,hs,ht,hs',ht',hne,hst]

include hn hB ha hst ht in
theorem project_join {J : Finset E} (hJ : Join g (insert s (singleton t)) J) :
    Join G {f s,f t} (J.map (j).toEmbedding) := by
  intro R
  rw [← cut_map g v k s t regions l hn hB ha R,← Finset.map_inter,card_map,
    pull_card g v k s t regions l hn hB hst ht]
  exact hJ _

theorem lift_pull (S : Finset (Finset V)) :
    pull g v k s t regions l hn hB
      (univ.filter (fun i => ∃ a : V, f a = i ∧ Contraction.block (regions.toFinset) a ∈ S)) =
      TwinStep.pull (regions.toFinset) S := by
  ext u
  simp [pull,TwinStep.pull]
  constructor
  · intro h
    obtain ⟨a,ha,hs⟩ := h
    rwa [ (vertexLab_same g v k s t regions l hn hB a u).mp ha] at hs
  · exact fun h => ⟨u,rfl,h⟩

include hn hB ha hst ht in
theorem lift_join {Q : Finset (Fin M)} (hQ : Join G {f s,f t} Q) :
    Join (TwinStep.contract g (regions.toFinset)) (TwinStep.tags (insert s (singleton t))) (Q.map (j).symm.toEmbedding) := by
  intro S
  let R : Finset (Fin N) := univ.filter (fun i => ∃ a : V, f a = i ∧ Contraction.block (regions.toFinset) a ∈ S)
  have he := hQ R
  rw [← cut_map g v k s t regions l hn hB ha R,
    pull_card g v k s t regions l hn hB hst ht, lift_pull] at he
  rw [TwinStep.pull_cut,TwinStep.pull_count ht]
  have hi : Q.map (j).symm.toEmbedding ∩ g.cut (TwinStep.pull (regions.toFinset) S) =
      (Q ∩ (g.cut (TwinStep.pull (regions.toFinset) S)).map (j).toEmbedding).map (j).symm.toEmbedding := by
    ext e
    simp
  rw [hi,card_map]
  exact he

include hn hB ha in
theorem lift_cap {Q : Finset (Fin M)} (hcap : ∀ a, (Q ∩ (G).cut {a}).card ≤ 2)
    (C : Finset V) (hc : C ∈ (regions.toFinset)) :
    ((Q.map (j).symm.toEmbedding) ∩ (TwinStep.contract g (regions.toFinset)).cut {C}).card ≤ 2 := by
  rw [TwinStep.pull_cut,TwinStep.pull_block hB hc]
  by_cases he : C.Nonempty
  · obtain ⟨u,hu⟩ := he
    have heq : pull g v k s t regions l hn hB {f u} = C := by
      ext z
      simp only [pull,mem_filter,mem_univ,true_and,mem_singleton]
      rw [vertexLab_same,TwinStep.exact_block hB hc hu]
      exact ⟨fun h => h ▸ (mem_insert_self _ _), TwinStep.exact_block hB hc⟩
    have hh := hcap (f u)
    rw [← cut_map g v k s t regions l hn hB ha,heq] at hh
    have hi : Q.map (j).symm.toEmbedding ∩ g.cut C =
        (Q ∩ (g.cut C).map (j).toEmbedding).map (j).symm.toEmbedding := by
      ext e
      simp
    rw [hi,card_map]
    exact hh
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp [Graph.cut]

theorem map_cost (J : Finset E) :
    cost (RuntimeInputV9.typedCost CP) (ind (J.map (j).toEmbedding)) = cost l (ind J) := by
  rw [cost_ind,cost_ind,sum_map]
  exact sum_congr rfl fun e _ => label_cost g v k s t regions l e

theorem lift_cost (Q : Finset (Fin M)) :
    cost l (ind (Q.map (j).symm.toEmbedding)) = cost (RuntimeInputV9.typedCost CP) (ind Q) := by
  rw [← map_cost g v k s t regions l]
  have he : (Q.map (j).symm.toEmbedding).map (j).toEmbedding = Q := by
    ext e
    simp
  rw [he]

include ht in
theorem terminalMask_pack :
    terminalMask p = mask (Equiv.refl (Fin N)) {f s,f t} := by
  unfold terminalMask
  change mask v ({s,t} : Finset V) ++ List.replicate (2 * RuntimeCompactTape.b (RuntimeCompactTape.pack g {s,t} v k regions l 0)) false = _
  rw [RuntimeCompactTape.b_pack]
  apply List.ext_getElem
  · simp [compile_n]
  · intro i hi hj
    have hlen : (mask v ({s,t} : Finset V)).length = nv := by simp
    have hr : i < N := by simpa using hj
    have hs := s_label_val g v k s t regions l hn hB ht
    have ht' := t_label_val g v k s t regions l hn hB ht
    have hR : (mask (Equiv.refl (Fin N)) {f s,f t})[i] = decide (i = (v s).val ∨ i = (v t).val) := by
      have hR' := mask_get (Equiv.refl (Fin N)) ({f s,f t} : Finset (Fin N)) ⟨i,hr⟩
      simp only [Equiv.refl_apply] at hR'
      rw [List.getD_eq_getElem _ _ hj] at hR'
      rw [hR']
      congr 1
      apply propext
      simp only [mem_insert,mem_singleton,← Fin.val_inj,hs,ht']
    rw [hR]
    by_cases h : i < nv
    · rw [List.getElem_append_left (by simpa [hlen] using h)]
      have hm := mask_get v ({s,t} : Finset V) (v.symm ⟨i,h⟩)
      simp only [Equiv.apply_symm_apply] at hm
      rw [List.getD_eq_getElem _ _ (by simpa [hlen] using h)] at hm
      rw [hm]
      congr 1
      apply propext
      simp only [mem_insert,mem_singleton,← Equiv.apply_eq_iff_eq v,Equiv.apply_symm_apply,← Fin.val_inj]
    · rw [List.getElem_append_right (by simpa [hlen] using Nat.le_of_not_gt h),List.getElem_replicate]
      have h' : ¬ (i = (v s).val ∨ i = (v t).val) := by
        have h1 := (v s).isLt
        have h2 := (v t).isLt
        omega
      simp [h']

theorem mask_lift (Q : Finset (Fin M)) :
    mask k (Q.map (j).symm.toEmbedding) = mask (Equiv.refl (Fin M)) Q := by
  unfold mask
  apply List.ext_getElem
  · simp [compile_m]
  · intro i hi hj
    simp only [List.getElem_ofFn,Equiv.refl_symm,Equiv.refl_apply]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Finset.mem_map,Equiv.toEmbedding_apply]
    change (∃ e ∈ Q, (j).symm e = k.symm ⟨i,_⟩) ↔ decide ((⟨i,by simpa using hj⟩ : Fin M) ∈ Q) = true
    rw [decide_eq_true_eq]
    have hval (e : Fin M) : (j).symm e = k.symm ⟨i,by simpa using hi⟩ ↔ e.val = i := by
      constructor
      · intro h
        have h' := congrArg (fun e => ((j) e).val) h
        simpa [edgeLab] using h'
      · intro h
        apply (j).injective
        apply Fin.ext
        simpa [edgeLab] using h
    simp only [hval]
    constructor
    · rintro ⟨e,he,he'⟩
      have hh : e = ⟨i,by simpa using hj⟩ := Fin.ext he'
      simpa [← hh] using he
    · intro he
      exact ⟨⟨i,by simpa using hj⟩,he,rfl⟩

include hn hB ha hst ht in
theorem projected_spec (hex : ∃ J, Join g (insert s (singleton t)) J) :
    ∃ Q : Finset E, projected p = mask k Q ∧
      Join (TwinStep.contract g (regions.toFinset)) (TwinStep.tags (insert s (singleton t))) Q ∧
      (∀ C ∈ (regions.toFinset), (Q ∩ (TwinStep.contract g (regions.toFinset)).cut {C}).card ≤ 2) ∧
      ∀ J, Join g (insert s (singleton t)) J → cost l (ind Q) ≤ cost l (ind J) := by
  obtain ⟨J,hJ⟩ := hex
  have hex' : ∃ Q, Join G {f s,f t} Q := ⟨_,project_join g v k s t regions l hn hB ha hst ht hJ⟩
  obtain ⟨q,hq,Q,hraw,hQ,_,hcap,hmin⟩ := RuntimeTwoTerminalCoreV11.shortest_support CP ha
    (labels_ne g v k s t regions l hn hB hst ht) hex'
  refine ⟨Q.map (j).symm.toEmbedding,?_,lift_join g v k s t regions l hn hB ha hst ht hQ,
    fun C hc => lift_cap g v k s t regions l hn hB ha hcap C hc,fun J hJ => ?_⟩
  · unfold projected
    dsimp only
    rw [terminalMask_pack g v k s t regions l hn hB ht,mask_lift]
    rw [s_label_val g v k s t regions l hn hB ht,t_label_val g v k s t regions l hn hB ht] at hq
    change RuntimePrune.prune ((RuntimeInputV9.rawNet CP,_),RuntimeTwoTerminalCoreV11.routeMask
      ((RuntimeMetricInput.shortestRoute (CP,((v s).val,(v t).val))).getD []) M) = _
    rw [hq]
    exact hraw
  · rw [lift_cost g v k s t regions l,← map_cost g v k s t regions l]
    exact hmin _ (project_join g v k s t regions l hn hB ha hst ht hJ)

end Packed

section Complete
variable {V E : Type} {nv ne : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (s t : V) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)


local notation "p" => pack g v k s t regions l
variable (hn : regions.Nodup) (hst : s ≠ t)
variable (lam : ∀ A ∈ (regions.toFinset), ∀ C ∈ (regions.toFinset), A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
variable (ht : ∀ C ∈ (regions.toFinset), Disjoint (insert s (singleton t)) C)
variable (hf : Contraction.FreeInterior g (regions.toFinset) l) (hl : ∀ e, 0 ≤ l e)
variable (hw : ∀ C ∈ (regions.toFinset), 0 ≤ w C)
variable (hex : ∃ J, Join g (insert s (singleton t)) J)

include hn hst lam ht hf hl hw hex in
/-- The actual native machine returns an exact optimal discounted,
minimal two-terminal join, and dominates every fractional comparator. -/
theorem optimize_spec :
    ∃ H, optimize p = mask k H ∧ Best g (insert s (singleton t)) l (regions.toFinset) w H ∧ Minimal g (insert s (singleton t)) H ∧
      (∀ C ∈ (regions.toFinset), mass (ind H) (g.cut C) ≤ 2) ∧
      ∀ z, EJ.Feas g (insert s (singleton t)) z → score g l (regions.toFinset) w H ≤ Interpolation.energy g l (regions.toFinset) w z := by
  let Bs := maxList regions
  have hBs : Bs.toFinset = TwinStep.tops (regions.toFinset) := maxList_set regions
  have hnB : Bs.Nodup := hn.filter _
  have hB : Contraction.Blocks Bs.toFinset := by rw [hBs]; exact TwinStep.tops_disjoint lam
  have hsub : Bs.toFinset ⊆ (regions.toFinset) := by rw [hBs]; exact filter_subset _ _
  have htB : ∀ C ∈ Bs.toFinset, Disjoint (insert s (singleton t)) C := fun C hc => ht C (hsub hc)
  let a := pack g v k s t Bs l
  have ha := compile_valid g v k s t Bs l hnB hB hl
  obtain ⟨Q,hrawQ,hQ,hcap,hmin⟩ := projected_spec g v k s t Bs l hnB hB ha hst htB hex
  let vs := RuntimeZeroForest.enum v
  let es := RuntimeZeroForest.enum k
  have hvs : ∀ u, u ∈ vs := fun u => RuntimeZeroForest.enum_complete v u
  have hes : ∀ e, e ∈ es := fun e => RuntimeZeroForest.enum_complete k e
  obtain ⟨D,hrawD,hacyc,hzero,hfree⟩ := RuntimeZeroForest.build_spec g v k regions l vs es hvs hes lam hf
  let G := ExecutableRestoreV8.scan g D vs es Bs Q
  have hr : ∀ C ∈ Bs.toFinset, C ∈ regions := fun C hc => List.mem_toFinset.mp (hsub hc)
  have heq : regions.filter (· ∈ Bs.toFinset) = Bs := by
    rw [hBs]
    rfl
  obtain ⟨hjoin,hcost,hinside⟩ := ExecutableRestoreV8.restore_spec
    hacyc vs es hvs hes regions hn hr hB hsub ht hl lam hfree
    (fun C hc e he _ _ => hzero e he) hQ hcap
  have hg : ExecutableRestoreV8.restorePick g D vs es regions Bs.toFinset (regions.toFinset) (insert s (singleton t)) l Q = G := by
    unfold ExecutableRestoreV8.restorePick
    rw [heq]
  rw [hg] at hjoin hcost hinside
  have hEven : Even ({s,t} : Finset V).card := by simp [hst]
  obtain ⟨H,hHG,hrawH,hH,hHmin⟩ :=
    RuntimeRestore.restorePrune_spec g (insert s (singleton t)) hEven v k vs es hvs hes D Q Bs hjoin
  have hcap' : ∀ C ∈ (regions.toFinset), mass (ind H) (g.cut C) ≤ 2 := by
    intro C hc
    obtain ⟨A,hA,hca⟩ := TwinStep.covered hc
    have hh := hinside A (by rwa [hBs]) C hc hca
    have hmon : mass (ind H) (g.cut C) ≤ mass (ind G) (g.cut C) := by
      rw [mass_ind,mass_ind]
      exact_mod_cast card_le_card (inter_subset_inter (show H ⊆ G from hHG) (Subset.refl (g.cut C)))
    exact hmon.trans hh
  have hb : Best g (insert s (singleton t)) l (regions.toFinset) w H := by
    have hscore : score g l (regions.toFinset) w H = cost l (ind H) := by
      unfold score
      rw [sum_eq_zero (fun C hc => by rw [max_eq_right (sub_nonpos.mpr (hcap' C hc)),mul_zero]),add_zero]
    refine ⟨hH,fun J hJ => ?_⟩
    rw [hscore]
    have hmon : cost l (ind H) ≤ cost l (ind G) := by
      rw [cost_ind,cost_ind]
      exact sum_le_sum_of_subset_of_nonneg hHG (fun e _ _ => hl e)
    refine hmon.trans (hcost.trans ((hmin J hJ).trans ?_))
    unfold score
    exact le_add_of_nonneg_right (sum_nonneg fun C hc => mul_nonneg (hw C hc) (le_max_right _ _))
  refine ⟨H,?_,hb,hHmin,hcap',fun z hz => TwinStep.best_le_fractional lam ht hf hl hw hb hz⟩
  have hd : forestInput p = RuntimeZeroForest.pack g v k regions l := rfl
  unfold optimize
  rw [maximalData_pack,hd,hrawD]
  dsimp only
  rw [show projected (pack g v k s t (maxList regions) l) = mask k Q from hrawQ]
  exact hrawH

end Complete
#print axioms optimize_time
#print axioms optimize_spec
#print axioms projected_spec
end PCTSP.RuntimeTwoTerminalDiscountV11
