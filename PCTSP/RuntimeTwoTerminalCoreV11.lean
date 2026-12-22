module

public import Mathlib.Data.List.GetD
public import PCTSP.TwoTerminalDiscountV11
public import PCTSP.RuntimeMetricInputSpecV10
public import PCTSP.RuntimeRestorePruneV9

@[expose] public section

/-! Native ordinary two-terminal optimization on a potentially disconnected
graph.  No LP solver or all-pairs connectivity hypothesis is needed. -/
namespace PCTSP.RuntimeTwoTerminalCoreV11
open Finset Model RuntimeInputV9 RuntimeMetricInput
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open ExecutableEulerV8 (Valid finish visits counts)
set_option maxHeartbeats 1500000

def used (q : RuntimeEuler.Route) (i : ℕ) : Bool :=
  q.any fun a => decide (a.1 = i)
def routeMask (q : RuntimeEuler.Route) (m : ℕ) : Mask :=
  (List.range m).map (used q)

theorem used_time : ComputableInPolyTime
    (fun z : RuntimeEuler.Route × ℕ => used z.1 z.2)
    (encProd RuntimeEuler.routeEnc encUnary) encBool := by
  let z := id' (encIn := encProd (encProd RuntimeEuler.routeEnc encUnary) RuntimeEuler.arcEnc)
  exact anyWithInput (test := fun (x : RuntimeEuler.Route × ℕ) (a : RuntimeEuler.Arc) => decide (a.1 = x.2))
    (fst RuntimeEuler.routeEnc encUnary) (z.snd'.fst'.decide_eq' z.fst'.snd')

theorem routeMask_time : ComputableInPolyTime
    (fun z : RuntimeEuler.Route × ℕ => routeMask z.1 z.2)
    (encProd RuntimeEuler.routeEnc encUnary) maskEnc := by
  let z := id' (encIn := encProd (encProd RuntimeEuler.routeEnc encUnary) encUnary)
  exact listTabulate (snd RuntimeEuler.routeEnc encUnary) (used_time.comp (z.fst'.fst'.prod z.snd'))

section Typed
variable (p : Input) (hp : RuntimeInputV9.Valid p)
local notation "V" => Fin (n p)
local notation "E" => Fin (m p)
local notation "g" => typedGraph p hp
local notation "c" => typedCost p
local notation "TR" => ExecutableEulerV8.Route V E

theorem count_pos (q : TR) (e : E) :
    0 < ExecutableEulerV8.counts q e ↔ ∃ a ∈ q, a.1 = e := by
  induction q with
  | nil => simp [ExecutableEulerV8.counts]
  | cons a q ih =>
    obtain ⟨i,w⟩ := a
    simp only [ExecutableEulerV8.counts,Pi.add_apply,unitEdge,List.mem_cons]
    by_cases h : e = i
    · subst i; simp
    · simp [h,Ne.symm h,ih]

theorem routeMask_pack (q : TR) :
    routeMask (pack p q) (m p) =
      mask (Equiv.refl E) (univ.filter fun e => 0 < ExecutableEulerV8.counts q e) := by
  rw [routeMask,RuntimeInputV9.mapRange_eq_ofFn]
  unfold mask
  congr 1
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [used,List.any_eq_true,RuntimeMetricInput.pack,RuntimeEuler.packRoute,
    List.mem_map,Equiv.refl_apply,exists_exists_and_eq_and,Fin.val_inj,
    mem_filter,mem_univ,true_and,count_pos]
  simp

/-- Raw odd-cut pruning actually works from any cover of odd cuts,
not only from an already parity-correct join. -/
theorem prune_cover (T : Finset V) (ht : Even T.card) (H : Finset E)
    (hH : EJ.Covers g T H) :
    ∃ J ⊆ H, RuntimePrune.prune ((rawNet p,mask (Equiv.refl V) T),mask (Equiv.refl E) H) =
      mask (Equiv.refl E) J ∧ Join g T J ∧ Minimal g T J := by
  let v := Equiv.refl V
  let k := Equiv.refl E
  let test := ActiveJoin.coverTest (RuntimeOddCut.sep g T ht v k)
  let es := RuntimePrune.order k
  let J := (JoinPrune.scan test es H).1
  have hall (e : E) : e ∈ es := by
    simp [es,RuntimePrune.order,List.mem_ofFn]
    exact ⟨k e,by simp⟩
  obtain ⟨hsub,hc,_,hw⟩ := JoinPrune.scan_spec
    (ActiveJoin.cover_exact (RuntimeOddCut.sep_spec g T ht v k)) es H hH
  have hW : ∀ e ∈ J, ∃ S, oddCut T S ∧ J ∩ (g).cut S = {e} :=
    fun e h => hw e h (hall e)
  have hj : Join g T J := EJ.join_of_witnesses hc hW
  have hn : rawNet p = RuntimeGraphOps.netPack g v k := by
    unfold rawNet RuntimeGraphOps.netPack
    congr 1
    apply List.ext_getElem
    · simp [m]
    · intro i hi hj
      let e : E := ⟨i,by simpa [m] using hi⟩
      simp only [List.getElem_map,List.getElem_ofFn]
      have h := rawNet_typedEnds p hp e
      rw [rawNet_record] at h
      rw [ends,List.getD_eq_getElem _ _ e.isLt] at h
      simp [v,k,e] at h ⊢
      exact h
  refine ⟨J,hsub,?_,hj,?_⟩
  · rw [hn,RuntimeGraphOps.netPack_encode g v k T ht]
    exact RuntimePrune.prune_mask g T ht v k H
  · intro I hi hI
    refine Subset.antisymm hi ?_
    intro e he
    obtain ⟨S,hs,hsole⟩ := hW e he
    obtain ⟨f,hf⟩ := RuntimeRestore.join_covers g T hI S hs
    have hh : f ∈ J ∩ (g).cut S := mem_inter.mpr ⟨hi (mem_inter.mp hf).1,(mem_inter.mp hf).2⟩
    rw [hsole,mem_singleton] at hh
    exact hh ▸ (mem_inter.mp hf).1

/-- The selected raw route is no more expensive than any join between
these two terminals, even when other vertices are isolated. -/
theorem shortest_pair {s t : V} (hst : s ≠ t)
    (hex : ∃ J, Join g {s,t} J) :
    ∃ q : TR, shortestRoute (p,(s.val,t.val)) = some (pack p q) ∧ Valid g s q ∧
      finish s q = t ∧ ∀ J, Join g {s,t} J →
        cost c (Model.counts (ExecutableEulerV8.counts q)) ≤ cost c (ind J) := by
  have candidate (J : Finset E) (hJ : Join g {s,t} J) :
      ∃ r, shortestRoute (p,(s.val,t.val)) = some r ∧ routeCost p r ≤ cost c (ind J) := by
    obtain ⟨b,hb,W,z,a,hw,_,hz⟩ := Matching.peel (T := {t})
      (by simpa using hst) (Matching.bits_parity hJ)
    have hbt : b = t := by simpa using hb
    subst b
    obtain ⟨q,hv,hfin,hq⟩ := route_of_walk p hp hw
    obtain ⟨q',hsub,hv',hfin',hnodup⟩ := simple_route p hp q hv
    have hcost : routeCost p (pack p q) ≤ cost c (ind J) := by
      rw [routeCost_pack,hq,← Matching.bits_ind]
      apply sum_le_sum
      intro e _
      have hh := congrFun hz e
      simp only [Pi.add_apply] at hh
      apply mul_le_mul_of_nonneg_left _ (typedCost_nonneg p hp e)
      simp only [Model.counts]
      exact_mod_cast (show z e ≤ Matching.bits J e by omega)
    obtain ⟨r,hr,hmin⟩ := rounds_complete p hp t (n p) s q' hv'
      (hfin'.trans hfin) (Nat.le_of_lt (simple_length p hnodup))
    exact ⟨r,hr,hmin.trans ((routeCost_mono p hp hsub).trans hcost)⟩
  obtain ⟨J,hJ⟩ := hex
  obtain ⟨r,hr,_⟩ := candidate J hJ
  obtain ⟨q,hpack,hv,hfinish⟩ := rounds_sound p hp t (n p) s hr
  refine ⟨q,hpack ▸ hr,hv,hfinish,fun K hK => ?_⟩
  obtain ⟨r',hr',hcost⟩ := candidate K hK
  have he : r' = r := Option.some.inj (hr'.symm.trans hr)
  rw [← routeCost_pack,← hpack,← he]
  exact hcost

/-- Combine shortest route, odd-cut pruning, and the simple-path lemma. -/
theorem shortest_support {s t : V} (hst : s ≠ t) (hex : ∃ J, Join g {s,t} J) :
    ∃ q : TR, shortestRoute (p,(s.val,t.val)) = some (pack p q) ∧
    ∃ Q : Finset E,
      RuntimePrune.prune ((rawNet p,mask (Equiv.refl V) {s,t}),routeMask (pack p q) (m p)) =
        mask (Equiv.refl E) Q ∧ Join g {s,t} Q ∧ Minimal g {s,t} Q ∧
      (∀ a, (Q ∩ (g).cut {a}).card ≤ 2) ∧
      ∀ J, Join g {s,t} J → cost c (ind Q) ≤ cost c (ind J) := by
  obtain ⟨q,hq,hv,hfin,hmin⟩ := shortest_pair p hp hst hex
  let H := univ.filter (fun e => 0 < ExecutableEulerV8.counts q e)
  have hw := ExecutableEulerV8.toWalk s q hv
  rw [hfin] at hw
  have hpar := (Matching.pair_walk hw (T := ∅) (r := 0)
    (by simpa using hst) (by simp)).mpr (by simp [Matching.Parity])
  have hj : Join g {s,t} (Matching.cancel (ExecutableEulerV8.counts q)) :=
    Matching.cancel_join (by simpa using hpar)
  have hcancel : Matching.cancel (ExecutableEulerV8.counts q) ⊆ H :=
    Matching.cancel_subset fun e he => mem_filter.mpr ⟨mem_univ _,he⟩
  have hcover : EJ.Covers g {s,t} H := by
    intro S hS
    obtain ⟨e,he⟩ := RuntimeRestore.join_covers g {s,t} hj S hS
    exact ⟨e,mem_inter.mpr ⟨hcancel (mem_inter.mp he).1,(mem_inter.mp he).2⟩⟩
  have hEven : Even ({s,t} : Finset V).card := by simp [hst]
  obtain ⟨Q,hsub,hraw,hQ,hQmin⟩ := prune_cover p hp {s,t} hEven H hcover
  have hbound : ∀ a, (Q ∩ (g).cut {a}).card ≤ 2 := by
    obtain ⟨K,hK,hjK,hcap⟩ := TwoTerminalDiscountV11.subjoin hst hQ
    rwa [hQmin K hK hjK] at hcap
  have hcost : cost c (ind Q) ≤ cost c (Model.counts (ExecutableEulerV8.counts q)) := by
    apply sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left _ (typedCost_nonneg p hp e)
    by_cases he : e ∈ Q
    · have hh := (mem_filter.mp (hsub he)).2
      simp [ind,Model.counts,he]
      exact_mod_cast (show 1 ≤ ExecutableEulerV8.counts q e by omega)
    · simp [ind,Model.counts,he]
  refine ⟨q,hq,Q,?_,hQ,hQmin,hbound,fun J hJ => hcost.trans (hmin J hJ)⟩
  rwa [routeMask_pack]

end Typed
#print axioms shortest_support
#print axioms routeMask_time
end PCTSP.RuntimeTwoTerminalCoreV11
