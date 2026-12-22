module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeMetricInputCoreV10
public import PCTSP.Closure

@[expose] public section

namespace PCTSP.RuntimeMetricInput
open Finset Model RuntimeInputV9
open RuntimeEuler (Route routeEnc)
open ExecutableEulerV8 (Valid finish visits counts)
set_option maxHeartbeats 1500000

variable (p : Input) (hp : RuntimeInputV9.Valid p)
local notation "V" => Fin (n p)
local notation "E" => Fin (m p)
local notation "g" => typedGraph p hp
local notation "c" => typedCost p
local notation "TR" => ExecutableEulerV8.Route V E

def pack (q : TR) : Route := RuntimeEuler.packRoute (Equiv.refl V) (Equiv.refl E) q

@[simp] theorem pack_nil : pack p ([] : TR) = [] := rfl
@[simp] theorem pack_cons (e : E) (w : V) (q : TR) :
    pack p ((e,w)::q) = (e.val,w.val)::pack p q := rfl

theorem routeCost_pack (q : TR) : routeCost p (pack p q) = cost c (Model.counts (counts q)) := by
  induction q with
  | nil => simp [routeCost,ExecutableEulerV8.counts,cost,Model.counts]
  | cons a q ih =>
    obtain ⟨e,w⟩ := a
    simp only [pack_cons,routeCost,List.map_cons,List.sum_cons,ExecutableEulerV8.counts,
      cost,Model.counts,Pi.add_apply,Nat.cast_add,mul_add,sum_add_distrib] at *
    rw [ih]
    simp [unitEdge,typedCost]

theorem ends_eq (e : E) : ends p e.val = (((g).a e).val,((g).b e).val) := by
  have hh := rawNet_typedEnds p hp e
  rw [rawNet_record] at hh
  exact hh

theorem seed_get (t v : V) :
    (seed p t.val).getD v.val none = if v = t then some [] else none := by
  have h : v.val < (seed p t.val).length := by simp [seed]
  rw [List.getD_eq_getElem _ _ h]
  simp [seed,← Fin.ext_iff]

theorem step_get (rs : Table) (v : V) :
    (step p rs).getD v.val none = stepAt (p,(rs,v.val)) := by
  have h : v.val < (step p rs).length := by simp [step]
  rw [List.getD_eq_getElem _ _ h]
  simp [step]

theorem probe_sound {rs : Table} {v : V} {q : Route} {e : E}
    (hq : q ∈ probe (p,(rs,v.val)) e.val) :
    ∃ (w : V) (tail : Route), Adj g e v w ∧
      rs.getD w.val none = some tail ∧ q = (e.val,w.val)::tail := by
  let w := if (ends p e.val).1 = v.val then (ends p e.val).2 else (ends p e.val).1
  change q ∈ (if ((ends p e.val).1 = v.val ∨ (ends p e.val).2 = v.val) ∧ w < n p then
      match rs.getD w none with | none => [] | some q => [(e.val,w)::q]
      else []) at hq
  by_cases hc : ((ends p e.val).1 = v.val ∨ (ends p e.val).2 = v.val) ∧ w < n p
  · rw [ite_eq_left hc] at hq
    cases ht : rs.getD w none with
    | none => rw [ht] at hq; simp at hq
    | some tail =>
      rw [ht] at hq
      let z : V := ⟨w,hc.2⟩
      refine ⟨z,tail,?_,ht,List.mem_singleton.mp hq⟩
      have hw : w = if ((g).a e).val = v.val then ((g).b e).val else ((g).a e).val := by
        simp [w,ends_eq p hp e]
      have hinc : ((g).a e).val = v.val ∨ ((g).b e).val = v.val := by
        simpa [ends_eq p hp e] using hc.1
      unfold Adj
      by_cases h : ((g).a e).val = v.val
      · exact Or.inl ⟨Fin.ext h,Fin.ext (by rw [show z.val = w from rfl,hw,ite_eq_left h])⟩
      · exact Or.inr ⟨Fin.ext (by rw [show z.val = w from rfl,hw,ite_eq_right h]),Fin.ext (hinc.resolve_left h)⟩
  · rw [ite_eq_right hc] at hq
    simp at hq

theorem probe_complete {rs : Table} {v w : V} {q : Route} {e : E}
    (ha : Adj g e v w) (hq : rs.getD w.val none = some q) :
    (e.val,w.val)::q ∈ probe (p,(rs,v.val)) e.val := by
  have hinc : (ends p e.val).1 = v.val ∨ (ends p e.val).2 = v.val := by
    rcases ha with ⟨a,b⟩|⟨a,b⟩ <;> simp [ends_eq p hp e,a,b]
  have hw : (if (ends p e.val).1 = v.val then (ends p e.val).2 else (ends p e.val).1) = w.val := by
    rcases ha with ⟨a,b⟩|⟨a,b⟩
    · simp [ends_eq p hp e,a,b]
    · simp only [ends_eq p hp e,a,b]
      split
      · omega
      · rfl
  change _ ∈ (if ((ends p e.val).1 = v.val ∨ (ends p e.val).2 = v.val) ∧
      (if (ends p e.val).1 = v.val then (ends p e.val).2 else (ends p e.val).1) < n p then
        match rs.getD (if (ends p e.val).1 = v.val then (ends p e.val).2 else (ends p e.val).1) none with
        | none => [] | some t => [(e.val,if (ends p e.val).1 = v.val then (ends p e.val).2 else (ends p e.val).1)::t]
      else [])
  rw [hw,ite_eq_left ⟨hinc,w.isLt⟩,hq]
  simp

/-- Every stored route is a valid witness from its index to the fixed target. -/
theorem rounds_sound (t : V) (k : ℕ) (v : V) {q : Route}
    (hq : (rounds p t.val k).getD v.val none = some q) :
    ∃ (a : TR), q = pack p a ∧ ExecutableEulerV8.Valid g v a ∧ finish v a = t := by
  induction k generalizing v q with
  | zero =>
    rw [rounds,Function.iterate_zero_apply,seed_get] at hq
    split at hq
    next ht =>
      simp only [Option.some.injEq] at hq
      subst q
      exact ⟨[],rfl,trivial,ht⟩
    next ht => contradiction
  | succ k ih =>
    rw [rounds,Function.iterate_succ_apply',step_get] at hq
    have hc := (pick_some hq).1
    rw [candidates,List.mem_append] at hc
    let rs := rounds p t.val k
    rcases hc with hc|hc
    · exact ih v (rowList_mem.mp hc)
    · obtain ⟨e,he,hpr⟩ := List.mem_flatMap.mp hc
      let j : E := ⟨e,List.mem_range.mp he⟩
      obtain ⟨w,tail,ha,hprev,hr⟩ := probe_sound p hp (rs := rs) (e := j) hpr
      obtain ⟨b,hb,hval,hfin⟩ := ih w hprev
      refine ⟨(j,w)::b,?_,⟨ha,hval⟩,hfin⟩
      rw [hr,hb]
      rfl

/-- Minimality after k rounds against every route of at most k edges. -/
theorem rounds_complete (t : V) (k : ℕ) (v : V) (a : TR)
    (hval : ExecutableEulerV8.Valid g v a) (hfin : finish v a = t) (hlen : a.length ≤ k) :
    ∃ q, (rounds p t.val k).getD v.val none = some q ∧
      routeCost p q ≤ routeCost p (pack p a) := by
  induction k generalizing v a with
  | zero =>
    have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
    subst a
    have hvt : v = t := hfin
    refine ⟨[],?_,le_rfl⟩
    rw [rounds,Function.iterate_zero_apply,seed_get]
    simp [hvt]
  | succ k ih =>
    let rs := rounds p t.val k
    let x := (p,(rs,v.val))
    have hc : ∃ q ∈ candidates x, routeCost p q ≤ routeCost p (pack p a) := by
      cases a with
      | nil =>
        obtain ⟨q,hq,hcost⟩ := ih v [] hval hfin (by simp)
        exact ⟨q,List.mem_append.mpr (Or.inl (rowList_mem.mpr hq)),hcost⟩
      | cons h tail =>
        obtain ⟨e,w⟩ := h
        obtain ⟨q,hq,hcost⟩ := ih w tail hval.2 hfin (by simp at hlen; omega)
        refine ⟨(e.val,w.val)::q,List.mem_append.mpr (Or.inr ?_),?_⟩
        · exact List.mem_flatMap.mpr ⟨e.val,List.mem_range.mpr e.isLt,
            probe_complete p hp hval.1 hq⟩
        · simp only [pack_cons,routeCost,List.map_cons,List.sum_cons]
          exact add_le_add_right hcost _
    obtain ⟨q,hq,hcost⟩ := hc
    obtain ⟨b,hb⟩ := pick_exists p (candidates x) (by intro h; rw [h] at hq; simp at hq)
    refine ⟨b,?_,((pick_some hb).2 q hq).trans hcost⟩
    rw [rounds,Function.iterate_succ_apply',step_get]
    exact hb

#print axioms rounds_sound
#print axioms rounds_complete

/-- A witness route can be reconstructed from any typed walk. -/
theorem route_of_walk {v t : V} {W : Finset V} {z : E → ℕ}
    (h : Walk g v t W z) : ∃ q : TR, ExecutableEulerV8.Valid g v q ∧
      finish v q = t ∧ counts q = z := by
  induction h with
  | stay v => exact ⟨[],trivial,rfl,rfl⟩
  | @step v u t e W z adj tail ih =>
    obtain ⟨q,hv,hf,hc⟩ := ih
    exact ⟨(e,u)::q,⟨adj,hv⟩,hf,congrArg (unitEdge e + ·) hc⟩

/-- If a vertex occurs on a route, retaining the suffix from that
occurrence preserves the finish and validity. -/
theorem suffix_at {v u : V} (q : TR) (hv : u ∈ v::q.map Prod.snd)
    (h : ExecutableEulerV8.Valid g v q) :
    ∃ b : TR, b.Sublist q ∧ ExecutableEulerV8.Valid g u b ∧ finish u b = finish v q ∧
      (u::b.map Prod.snd).Sublist (v::q.map Prod.snd) := by
  induction q generalizing v with
  | nil =>
    have hu : u = v := by simpa using hv
    subst v
    exact ⟨[],List.Sublist.refl _,trivial,rfl,List.Sublist.refl _⟩
  | cons a q ih =>
    obtain ⟨e,w⟩ := a
    rcases List.mem_cons.mp hv with h1|h1
    · subst v
      exact ⟨(e,w)::q,List.Sublist.refl _,h,rfl,List.Sublist.refl _⟩
    · obtain ⟨b,hb,hv,hf,hs⟩ := ih (v := w) h1 h.2
      exact ⟨b,hb.cons _,hv,hf,hs.cons _⟩

/-- Delete closed excursions until all vertex occurrences are distinct.
The resulting route uses a sublist of the original edge/arrival sequence. -/
theorem simple_route {v : V} (q : TR) (h : ExecutableEulerV8.Valid g v q) :
    ∃ b : TR, b.Sublist q ∧ ExecutableEulerV8.Valid g v b ∧ finish v b = finish v q ∧
      (v::b.map Prod.snd).Nodup := by
  induction q generalizing v with
  | nil => exact ⟨[],List.Sublist.refl _,trivial,rfl,by simp⟩
  | cons a q ih =>
    obtain ⟨e,w⟩ := a
    obtain ⟨b,hb,hvalid,hfin,hnodup⟩ := ih (v := w) h.2
    by_cases hv : v ∈ w::b.map Prod.snd
    · obtain ⟨a,hs,hva,hfa,hs'⟩ := suffix_at p hp b hv hvalid
      exact ⟨a,(hs.trans hb).cons _,hva,hfa.trans hfin,List.Nodup.sublist hs' hnodup⟩
    · exact ⟨(e,w)::b,hb.cons_cons _,⟨h.1,hvalid⟩,hfin,List.nodup_cons.mpr ⟨hv,hnodup⟩⟩

theorem simple_length {v : V} {q : TR} (hn : (v::q.map Prod.snd).Nodup) :
    q.length < n p := by
  have hc := Finset.card_le_univ (v::q.map Prod.snd).toFinset
  rw [List.toFinset_card_of_nodup hn] at hc
  simp at hc
  omega

include hp in
theorem routeCost_mono {a b : TR} (h : a.Sublist b) :
    routeCost p (pack p a) ≤ routeCost p (pack p b) := by
  unfold routeCost pack RuntimeEuler.packRoute
  apply ((h.map _).map _).sum_le_sum
  intro r hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨e,w⟩,he,rfl⟩ := List.mem_map.mp hb
  exact typedCost_nonneg p hp e

/-- Metric length of the endpoints is no larger than the original
length of any typed route, by triangle inequalities along the route. -/
theorem metric_le_route {d : V → V → ℚ} (hm : Split.Metric d)
    (he : ∀ e : E, d ((g).a e) ((g).b e) ≤ c e)
    (q : TR) (v : V) (hv : ExecutableEulerV8.Valid g v q) :
    d v (finish v q) ≤ routeCost p (pack p q) := by
  induction q generalizing v with
  | nil => simp [hm.self,finish,routeCost]
  | cons a q ih =>
    obtain ⟨e,w⟩ := a
    have hh : d v w ≤ c e := by
      rcases hv.1 with h|h
      · simpa [h.1,h.2] using he e
      · simpa [h.1,h.2,hm.symm w v] using he e
    have ht := ih w hv.2
    have htri := hm.tri v w (finish w q)
    simp only [pack_cons,routeCost,List.map_cons,List.sum_cons,finish] at *
    change d v (finish w q) ≤ c e + _
    linarith

/-- Native shortest-path witnesses coincide with a mathematical metric
closure. Each path is encoded with original edge labels and arrivals. -/
theorem shortest_refines (hc : Connected g) :
    ∃ d : V → V → ℚ, Split.Metric d ∧ (∀ e : E, d ((g).a e) ((g).b e) ≤ c e) ∧
      ∀ a b : V, ∃ q : TR,
        shortest (p,(a.val,b.val)) = some (d a b,pack p q) ∧
        ExecutableEulerV8.Valid g a q ∧ finish a q = b ∧
        cost c (Model.counts (counts q)) = d a b := by
  obtain ⟨d,hd,he,hpaths⟩ := metric_closure hc (typedCost_nonneg p hp)
  refine ⟨d,hd,he,?_⟩
  intro a b
  obtain ⟨W,z,hw,hcost⟩ := hpaths a b
  obtain ⟨q,hvalid,hfin,hq⟩ := route_of_walk p hp hw
  obtain ⟨bq,hs,hvalid',hf',hnodup⟩ := simple_route p hp q hvalid
  have hbq : routeCost p (pack p bq) ≤ d a b := by
    refine (routeCost_mono p hp hs).trans ?_
    rw [routeCost_pack,hq,hcost]
  obtain ⟨r,hr,hmin⟩ := rounds_complete p hp b (n p) a bq hvalid' (hf'.trans hfin)
    (Nat.le_of_lt (simple_length p hnodup))
  obtain ⟨s,hpack,hv,hf⟩ := rounds_sound p hp b (n p) a hr
  have hle : routeCost p r ≤ d a b := hmin.trans hbq
  have hge := metric_le_route p hp hd he s a hv
  rw [hf,←hpack] at hge
  have heq := le_antisymm hle hge
  refine ⟨s,?_,hv,hf,?_⟩
  · unfold shortest shortestRoute
    rw [hr]
    change some (routeCost p r,r) = some (d a b,pack p s)
    rw [heq,hpack]
  · rw [←routeCost_pack,←hpack,heq]

#print axioms shortest_refines
end PCTSP.RuntimeMetricInput
