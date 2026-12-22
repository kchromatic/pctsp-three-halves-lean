module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeMultiPortTapeSpecV11

@[expose] public section

namespace PCTSP.RuntimeMultiPortTape
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeMultiPortLabels (AV AE portVal edgeIndex portEmb edgeEmb)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ}
variable (g : Graph V E) (Y : Finset V) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (Bs : List (Finset V)) (c z : E → ℚ) (q : Finset V → ℕ)
variable (hn : Bs.Nodup) (hb : Contraction.Blocks Bs.toFinset)
local notation "raw" => (RuntimeCompactTape.pack g Y v k Bs c z,Bs.map fun C => (q C : ℚ))
local notation "B" => Bs.toFinset
local notation "G" => TwinStep.contract g B
local notation "W" => (2*(ne+1))
local notation "p" => (ports q Bs ne)
local notation "N" => (nv+(W+1)*Bs.length)
local notation "D" => (W*W*ne+W*Bs.length)
local notation "A" => CompactMultiPort.graph g B p
local notation "φ" => portEmb v Bs p W (ports_le Bs q) hb
local notation "ψ" => edgeEmb k Bs g p W (ports_le Bs q)
local notation "A'" => RuntimeCompactTape.pushGraph A φ
local notation "U" => Finset.map φ (Compact.terminals (CompactMultiPort.livePorts B p) (MultiPortV6.terms p (TwinStep.tags Y) B))

def rawEntry (r : Fin D) : RuntimeCompactTape.Entry := (entries raw).getD r.val ((0,0),(0,0))

theorem entries_ofFn : entries raw = List.ofFn (rawEntry g Y v k Bs c z q) := by
  apply List.ext_getElem
  · simp [entries_length]
  · intro j hj hj'
    rw [List.getElem_ofFn]
    exact (List.getD_eq_getElem _ _ hj).symm

include g v k in
theorem N_pos_of_edge (r : Fin D) : 0 < N := by
  by_contra! h
  have hnv : nv = 0 := by omega
  have hmul : (W+1)*Bs.length=0 := by omega
  have hBs : Bs.length = 0 := (Nat.mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hD : 0 < D := Nat.zero_lt_of_lt r.isLt
  have hne : 0 < ne := by
    by_contra! hh
    have he : ne = 0 := by omega
    simp [he,hBs] at hD
  have e : E := k.symm ⟨0,hne⟩
  have i : Fin nv := v (g.a e)
  exact (by have := i.isLt; omega : False)

include hn hb in
theorem rawEntry_live (e : AE Bs g p) :
    rawEntry g Y v k Bs c z q (ψ e) =
      (((φ ((A).a e)).val,(φ ((A).b e)).val),
        (MultiPortV6.base G p c e.val, CompactMultiPort.splitVector g B p z e)) :=
  live_entry g Y v k Bs c z q hn hb e

include hn hb in
theorem rawEntry_pad (r : Fin D) (hr : r ∉ (univ : Finset (AE Bs g p)).map ψ) :
    rawEntry g Y v k Bs c z q r = ((0,0),(0,0)) := by
  apply padded_entry g Y v k Bs c z q hn hb r.val r.isLt
  intro e he
  exact hr (mem_map.mpr ⟨e,mem_univ _,Fin.ext he⟩)

include hn hb in
theorem entry_end_bounds (r : Fin D) :
    (rawEntry g Y v k Bs c z q r).1.1 < N ∧ (rawEntry g Y v k Bs c z q r).1.2 < N := by
  by_cases hr : r ∈ (univ : Finset (AE Bs g p)).map ψ
  · obtain ⟨e,_,rfl⟩ := mem_map.mp hr
    rw [rawEntry_live g Y v k Bs c z q hn hb]
    exact ⟨(φ ((A).a e)).isLt,(φ ((A).b e)).isLt⟩
  · rw [rawEntry_pad g Y v k Bs c z q hn hb r hr]
    exact ⟨N_pos_of_edge g v k Bs r,N_pos_of_edge g v k Bs r⟩

def paddedGraph : Graph (Fin N) (Fin D) where
  a r := ⟨(rawEntry g Y v k Bs c z q r).1.1,(entry_end_bounds g Y v k Bs c z q hn hb r).1⟩
  b r := ⟨(rawEntry g Y v k Bs c z q r).1.2,(entry_end_bounds g Y v k Bs c z q hn hb r).2⟩

def paddedBase (r : Fin D) : ℚ := (rawEntry g Y v k Bs c z q r).2.1
def paddedSplit (r : Fin D) : ℚ := (rawEntry g Y v k Bs c z q r).2.2
def paddedMarked (r : Fin D) : ℚ := marked raw (rawEntry g Y v k Bs c z q r)

local notation "PG" => paddedGraph g Y v k Bs c z q hn hb
local notation "PB" => paddedBase g Y v k Bs c z q
local notation "PX" => paddedSplit g Y v k Bs c z q
local notation "PC" => paddedMarked g Y v k Bs c z q
local notation "xx" => CompactMultiPort.splitVector g B p z
local notation "cc" => CompactMultiPort.markedVector g B p z c
local notation "bb" => (fun e : AE Bs g p => MultiPortV6.base G p c e.val)

include hn hb in
theorem paddedGraph_cut (S : Finset (Fin N)) : (PG).cut S = ((A').cut S).map ψ := by
  apply RuntimeEdgePadding.cut_map A' PG ψ
  · intro e
    apply Fin.ext
    exact congrArg (fun x : RuntimeCompactTape.Entry => x.1.1) (rawEntry_live g Y v k Bs c z q hn hb e)
  · intro e
    apply Fin.ext
    exact congrArg (fun x : RuntimeCompactTape.Entry => x.1.2) (rawEntry_live g Y v k Bs c z q hn hb e)
  · intro j hj
    apply Fin.ext
    change (rawEntry g Y v k Bs c z q j).1.1 = (rawEntry g Y v k Bs c z q j).1.2
    rw [rawEntry_pad g Y v k Bs c z q hn hb j hj]

include hn hb in
theorem paddedBase_live (e : AE Bs g p) : PB (ψ e) = bb e := by
  simp [paddedBase,rawEntry_live g Y v k Bs c z q hn hb]
include hn hb in
theorem paddedSplit_live (e : AE Bs g p) : PX (ψ e) = xx e := by
  simp [paddedSplit,rawEntry_live g Y v k Bs c z q hn hb]
include hn hb in
theorem paddedSplit_pad (r : Fin D) (hr : r ∉ (univ : Finset (AE Bs g p)).map ψ) : PX r = 0 := by
  simp [paddedSplit,rawEntry_pad g Y v k Bs c z q hn hb r hr]

include hn hb in
theorem toll_eq : toll raw = cost (MultiPortV6.base G p c) (MultiPortV6.split G p B z) + 1 := by
  have hh := RuntimeEdgePadding.fractional_cost ψ (paddedSplit_live g Y v k Bs c z q hn hb)
    (paddedBase_live g Y v k Bs c z q hn hb) (paddedSplit_pad g Y v k Bs c z q hn hb)
  have hz := Compact.cost_restrict (MultiPortV6.base G p c) _ (CompactMultiPort.split_supported g B p z)
  unfold toll
  rw [entries_ofFn g Y v k Bs c z q,List.map_ofFn,List.sum_ofFn]
  change cost PB PX + 1 = _
  rw [hh]
  exact congrArg (fun t : ℚ => t+1) hz

include hn hb in
theorem paddedMarked_live (e : AE Bs g p) : PC (ψ e) = cc e := by
  unfold paddedMarked
  rw [rawEntry_live g Y v k Bs c z q hn hb]
  let a := (A).a e
  let d := (A).b e
  have h : portVal v Bs p W a.val = portVal v Bs p W d.val ↔ a.val = d.val :=
    ⟨fun h => congrArg Subtype.val (RuntimeMultiPortLabels.portVal_inj v Bs p W (ports_le Bs q) hb h),fun h => congrArg (portVal v Bs p W) h⟩
  unfold CompactMultiPort.markedVector MultiPortV6.markedCost Twins.marked
  simp only [marked,Graph.cut,mem_filter,mem_univ,true_and,mem_singleton]
  rw [RuntimeCompactTape.surcharge_sum,toll_eq g Y v k Bs c z q hn hb]
  change bb e + (if decide (portVal v Bs p W a.val = portVal v Bs p W d.val) then 0 else
    (if activeLeaf raw (portVal v Bs p W a.val) then _ else 0)+
    (if activeLeaf raw (portVal v Bs p W d.val) then _ else 0)) =
    bb e + (if a.val = d.val then 0 else
    (if a.val ∈ MultiPortV6.leaves p B then _ else 0)+(if d.val ∈ MultiPortV6.leaves p B then _ else 0))
  rw [activeLeaf_live g Y v k Bs c z q hb a,activeLeaf_live g Y v k Bs c z q hb d]
  simp [h]

include hn hb in
theorem paddedMarked_pad (r : Fin D) (hr : r ∉ (univ : Finset (AE Bs g p)).map ψ) : PC r = 0 := by
  simp [paddedMarked,rawEntry_pad g Y v k Bs c z q hn hb r hr,marked]

include hn hb in
theorem paddedSplit_nonneg (hx : ∀ e, 0 ≤ xx e) : ∀ r, 0 ≤ PX r := by
  intro r
  by_cases hr : r ∈ (univ : Finset (AE Bs g p)).map ψ
  · obtain ⟨e,_,rfl⟩ := mem_map.mp hr
    rw [paddedSplit_live g Y v k Bs c z q hn hb]
    exact hx e
  · rw [paddedSplit_pad g Y v k Bs c z q hn hb r hr]

include hn hb in
theorem paddedMarked_nonneg (hc : ∀ e, 0 ≤ cc e) : ∀ r, 0 ≤ PC r := by
  intro r
  by_cases hr : r ∈ (univ : Finset (AE Bs g p)).map ψ
  · obtain ⟨e,_,rfl⟩ := mem_map.mp hr
    rw [paddedMarked_live g Y v k Bs c z q hn hb]
    exact hc e
  · rw [paddedMarked_pad g Y v k Bs c z q hn hb r hr]

include hn hb in
theorem padded_feasible (hx : EJ.Feas A (Compact.terminals (CompactMultiPort.livePorts B p)
    (MultiPortV6.terms p (TwinStep.tags Y) B)) xx) : EJ.Feas PG U PX :=
  RuntimeEdgePadding.feas_of_pad A' PG ψ (paddedGraph_cut g Y v k Bs c z q hn hb)
    (paddedSplit_live g Y v k Bs c z q hn hb) (paddedSplit_nonneg g Y v k Bs c z q hn hb hx.1)
    (RuntimeCompactTape.feas_push A _ φ xx hx)

include hn hb in
theorem padded_join (I : Finset (Fin D)) (hc : ∀ e, 0 ≤ cc e)
    (hj : Join PG U I) (hcost : cost PC (ind I) ≤ cost PC PX) :
    Join A (Compact.terminals (CompactMultiPort.livePorts B p) (MultiPortV6.terms p (TwinStep.tags Y) B)) (RuntimeEdgePadding.pull ψ I) ∧
      cost cc (ind (RuntimeEdgePadding.pull ψ I)) ≤ cost cc xx := by
  obtain ⟨hj',hc'⟩ := RuntimeEdgePadding.solve_pull A' PG ψ (paddedGraph_cut g Y v k Bs c z q hn hb)
    (paddedSplit_live g Y v k Bs c z q hn hb) (paddedMarked_live g Y v k Bs c z q hn hb)
    (paddedSplit_pad g Y v k Bs c z q hn hb) (paddedMarked_nonneg g Y v k Bs c z q hn hb hc) hj hcost
  exact ⟨RuntimeCompactTape.join_pull A _ φ _ hj',hc'⟩

include hn hb in
theorem compile_spec_from_terminals (hterm : terminals raw = mask (Equiv.refl _) U) :
    compile raw = RuntimeCompactJoin.input PG U (Equiv.refl _) (Equiv.refl _) PC PX := by
  unfold compile RuntimeCompactJoin.input
  rw [vertexCount_pack,entries_ofFn g Y v k Bs c z q,hterm]
  simp [List.map_ofFn,Function.comp_def,RuntimeActiveData.costList,paddedGraph,paddedMarked,paddedSplit]

end PCTSP.RuntimeMultiPortTape
