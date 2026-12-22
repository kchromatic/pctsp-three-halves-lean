module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeInputV9
public import PCTSP.RuntimeEulerBridgeV8
public import PCTSP.RuntimeGraphOpsSpecV9

@[expose] public section

/-! Bellman–Ford on the actual named-edge graph. Store only path witnesses
in the table, not potentially growing rational arithmetic states. Exact
rational costs are recomputed by a bounded-list sum. This yields polynomial
time even for malformed raw data. -/
namespace PCTSP.RuntimeMetricInput
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow
open Finset
open RuntimeInputV9
open RuntimeEuler (Route routeEnc)

abbrev Query := Input × (ℕ × ℕ)
abbrev queryEnc := encProd inputEnc (encProd encUnary encUnary)
abbrev Row := Option Route
abbrev rowEnc := encSilentOption routeEnc
abbrev Table := List Row
abbrev tableEnc := encList rowEnc

def routeCost (p : Input) (q : Route) : ℚ :=
  (q.map fun a => (costs p).getD a.1 0).sum

theorem routeCost_time : ComputableInPolyTime (fun z : Input × Route => routeCost z.1 z.2)
    (encProd inputEnc routeEnc) encRat := by
  let z := id' (encIn := encProd (encProd inputEnc routeEnc) RuntimeEuler.arcEnc)
  exact rat_sum.comp (mapWithInput (snd inputEnc routeEnc)
    (listGetDWithInput (costs_time.comp z.fst'.fst') z.snd'.fst' 0))

def pick (p : Input) (qs : List Route) : Option Route :=
  qs.find? fun a => !(qs.any fun b => decide (routeCost p b < routeCost p a))

theorem pick_time : ComputableInPolyTime (fun z : Input × List Route => pick z.1 z.2)
    (encProd inputEnc (encList routeEnc)) rowEnc := by
  let z := id' (encIn := encProd (encProd (encProd inputEnc (encList routeEnc)) routeEnc) routeEnc)
  have a := routeCost_time.comp (z.fst'.fst'.fst'.prod z.fst'.snd')
  have b := routeCost_time.comp (z.fst'.fst'.fst'.prod z.snd')
  have bad := anyWithInput (test := fun (x : (Input × List Route) × Route) q =>
    decide (routeCost x.1.1 q < routeCost x.1.1 x.2)) (fst _ _).snd' (rat_lt' b a)
  exact findWithInput (test := fun (x : Input × List Route) q =>
    !(x.2.any fun b => decide (routeCost x.1 b < routeCost x.1 q))) (snd _ _)
    (bool_not.comp bad)

theorem pick_some {p : Input} {qs : List Route} {q : Route}
    (h : pick p qs = some q) :
    q ∈ qs ∧ ∀ t ∈ qs, routeCost p q ≤ routeCost p t := by
  unfold pick at h
  have hm := List.mem_of_find?_eq_some h
  have hf : (!(qs.any fun b => decide (routeCost p b < routeCost p q))) = true :=
    List.find?_some (p := fun a => !(qs.any fun b => decide (routeCost p b < routeCost p a))) h
  refine ⟨hm,fun t ht => le_of_not_gt ?_⟩
  intro hc
  have hb : (qs.any fun b => decide (routeCost p b < routeCost p q)) = true :=
    List.any_eq_true.mpr ⟨t,ht,by simp [hc]⟩
  simp [hb] at hf

theorem pick_exists (p : Input) (qs : List Route) (hn : qs ≠ []) :
    ∃ q, pick p qs = some q := by
  obtain ⟨q,hq,hmin⟩ := qs.toFinset.exists_min_image (routeCost p)
    (by simpa [List.toFinset_nonempty_iff] using hn)
  have ht : (!(qs.any fun b => decide (routeCost p b < routeCost p q))) = true := by
    rw [Bool.not_eq_true',List.any_eq_false]
    intro b hb hh
    exact (not_lt_of_ge (hmin b (List.mem_toFinset.mpr hb))) (of_decide_eq_true hh)
  cases h : pick p qs with
  | none =>
    unfold pick at h
    have hnone := List.find?_eq_none.mp h
    rw [List.mem_toFinset] at hq
    have := hnone q hq
    simp [ht] at this
  | some a => exact ⟨a,rfl⟩

abbrev StepInput := Input × (Table × ℕ)
abbrev stepInputEnc := encProd inputEnc (encProd tableEnc encUnary)

/-- For an edge touching v, prefix its arrival label to a previous route.
The range check on the arrival label is useful for all raw inputs. -/
def probe (x : StepInput) (e : ℕ) : List Route :=
  let ab := ends x.1 e
  let v := x.2.2
  let w := if ab.1 = v then ab.2 else ab.1
  let tail := x.2.1.getD w none
  if (ab.1 = v ∨ ab.2 = v) ∧ w < n x.1 then
    match tail with
    | none => []
    | some q => [(e,w)::q]
  else []

def rowList (r : Row) : List Route :=
  match r with
  | none => []
  | some q => [q]

theorem rowList_time : ComputableInPolyTime rowList rowEnc (encList routeEnc) := by
  let x := id' (encIn := rowEnc)
  have q := optionGetDWithInput x (const [])
  have h := (ComputableInPolyTime.cons routeEnc).comp (q.prod (const []))
  apply ((optionIsSome x).ite h (const [])).of_enc_eq
  intro r; cases r <;> simp [rowList,Function.comp_apply]

theorem probe_time : ComputableInPolyTime (fun z : StepInput × ℕ => probe z.1 z.2)
    (encProd stepInputEnc encUnary) (encList routeEnc) := by
  let p := fst stepInputEnc encUnary
  let e := snd stepInputEnc encUnary
  have ab := ends_time.comp (p.fst'.prod e)
  have v := p.snd'.snd'
  have a := ab.fst'.decide_eq' v
  have b := ab.snd'.decide_eq' v
  have w := a.ite ab.snd' ab.fst'
  have tail := listGetDWithInput p.snd'.fst' w none
  have less := unary_lt.comp (w.prod (n_time.comp p.fst'))
  have hit := bool_and.comp ((bool_or.comp (a.prod b)).prod less)
  have arc := e.prod w
  have q := optionGetDWithInput tail (const [])
  have pref := (ComputableInPolyTime.cons RuntimeEuler.arcEnc).comp (arc.prod q)
  have out := (ComputableInPolyTime.cons routeEnc).comp (pref.prod (const []))
  apply ((bool_and.comp (hit.prod (optionIsSome tail))).ite out (const [])).of_enc_eq
  intro x
  rcases x with ⟨⟨p,rs,v⟩,e⟩
  simp only [probe,Function.comp_apply]
  by_cases ha : (ends p e).1 = v <;> by_cases hb : (ends p e).2 = v <;>
    simp [ha,hb] <;> split <;> simp_all <;> split <;> simp_all

def candidates (x : StepInput) : List Route :=
  rowList (x.2.1.getD x.2.2 none) ++
    (List.range (m x.1)).flatMap (probe x)

theorem candidates_time : ComputableInPolyTime candidates stepInputEnc (encList routeEnc) := by
  let x := id' (encIn := stepInputEnc)
  have a := rowList_time.comp (listGetDWithInput x.snd'.fst' x.snd'.snd' none)
  have b := flatMapWithInput (f := probe) (range.comp (m_time.comp x.fst')) probe_time
  exact (listAppend routeEnc).comp (a.prod b)

def stepAt (x : StepInput) : Row := pick x.1 (candidates x)

theorem stepAt_time : ComputableInPolyTime stepAt stepInputEnc rowEnc :=
  pick_time.comp ((fst inputEnc _).prod candidates_time)

def step (p : Input) (rs : Table) : Table :=
  (List.range (n p)).map fun v => stepAt (p,(rs,v))

theorem step_time : ComputableInPolyTime (fun z : Input × Table => step z.1 z.2)
    (encProd inputEnc tableEnc) tableEnc := by
  let x := id' (encIn := encProd (encProd inputEnc tableEnc) encUnary)
  exact listTabulate (n_time.comp (fst _ _))
    (stepAt_time.comp (x.fst'.fst'.prod (x.fst'.snd'.prod x.snd')))

def seed (p : Input) (t : ℕ) : Table :=
  (List.range (n p)).map fun v => if v = t then some [] else none

theorem seed_time : ComputableInPolyTime (fun z : Input × ℕ => seed z.1 z.2)
    (encProd inputEnc encUnary) tableEnc := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) encUnary)
  apply listTabulate (n_time.comp (fst _ _))
  exact ((x.snd'.decide_eq' x.fst'.snd').ite (const (encOut := rowEnc) (some [])) (const none)).of_enc_eq fun _ => by simp

def rounds (p : Input) (t k : ℕ) : Table :=
  (step p)^[k] (seed p t)

def shortestRoute (z : Query) : Row :=
  (rounds z.1 z.2.2 (n z.1)).getD z.2.1 none

def shortest (z : Query) : Option (ℚ × Route) :=
  (shortestRoute z).map fun q => (routeCost z.1 q,q)

/-- Table shape is independent of validity and rational cost signs. -/
def Shape (p : Input) (k : ℕ) (rs : Table) : Prop :=
  rs.length = n p ∧ ∀ q : Route, some q ∈ rs →
    q.length ≤ k ∧ ∀ a ∈ q, a.1 < m p ∧ a.2 < n p

theorem getD_mem {rs : Table} {v : ℕ} {q : Route}
    (h : rs.getD v none = some q) : some q ∈ rs := by
  by_cases hv : v < rs.length
  · rw [List.getD_eq_getElem _ _ hv] at h
    exact List.mem_of_getElem h
  · rw [List.getD_eq_default _ _ (by omega)] at h
    contradiction

theorem rowList_mem {r : Row} {q : Route} :
    q ∈ rowList r ↔ r = some q := by
  cases r <;> simp [rowList,eq_comm]

theorem seed_shape (p : Input) (t : ℕ) : Shape p 0 (seed p t) := by
  refine ⟨by simp [seed],?_⟩
  intro q hq
  unfold seed at hq
  obtain ⟨v,hv,hh⟩ := List.mem_map.mp hq
  split at hh <;> simp_all

theorem candidate_shape (p : Input) (k : ℕ) (rs : Table)
    (hs : Shape p k rs) (v : ℕ) (q : Route)
    (hq : q ∈ candidates (p,(rs,v))) :
    q.length ≤ k+1 ∧ ∀ a ∈ q, a.1 < m p ∧ a.2 < n p := by
  rw [candidates,List.mem_append] at hq
  rcases hq with hq|hq
  · obtain ⟨hl,ha⟩ := hs.2 _ (getD_mem (rowList_mem.mp hq))
    exact ⟨by omega,ha⟩
  · obtain ⟨e,he,hq⟩ := List.mem_flatMap.mp hq
    have he := List.mem_range.mp he
    let w := if (ends p e).1 = v then (ends p e).2 else (ends p e).1
    change q ∈ (if ((ends p e).1 = v ∨ (ends p e).2 = v) ∧ w < n p then
      match rs.getD w none with | none => [] | some q => [(e,w)::q]
      else []) at hq
    by_cases hc : ((ends p e).1 = v ∨ (ends p e).2 = v) ∧ w < n p
    · rw [ite_eq_left hc] at hq
      cases ht : rs.getD w none with
      | none => rw [ht] at hq; simp at hq
      | some r =>
        rw [ht] at hq
        have hq' := List.mem_singleton.mp hq
        subst q
        obtain ⟨hl,ha⟩ := hs.2 _ (getD_mem ht)
        refine ⟨by simp; omega,?_⟩
        intro a h
        rcases List.mem_cons.mp h with h|h
        · subst a
          exact ⟨he,hc.2⟩
        · exact ha a h
    · rw [ite_eq_right hc] at hq
      simp at hq

theorem step_shape (p : Input) (k : ℕ) (rs : Table) (hs : Shape p k rs) :
    Shape p (k+1) (step p rs) := by
  refine ⟨by simp [step],?_⟩
  intro q hq
  unfold step at hq
  obtain ⟨v,hv,hh⟩ := List.mem_map.mp hq
  exact candidate_shape p k rs hs v q (pick_some hh).1

theorem rounds_shape (p : Input) (t k : ℕ) : Shape p k (rounds p t k) := by
  induction k with
  | zero => exact seed_shape p t
  | succ k ih =>
    rw [rounds,Function.iterate_succ_apply']
    exact step_shape p k _ ih

def arcWidth (p : Input) : ℕ := 2*m p+1+n p

def tableWidth (p : Input) : ℕ :=
  n p * (2*(1+n p*(2*arcWidth p+1))+1)

theorem table_size (p : Input) (k : ℕ) (hk : k ≤ n p) (rs : Table)
    (hs : Shape p k rs) : (tableEnc rs).length ≤ tableWidth p := by
  have ha (a : RuntimeEuler.Arc) (h : a.1 < m p ∧ a.2 < n p) :
      (RuntimeEuler.arcEnc a).length ≤ arcWidth p := by
    simp [RuntimeEuler.arcEnc,encUnary_apply,arcWidth]
    omega
  have hq (q : Route) (hm : some q ∈ rs) :
      (routeEnc q).length ≤ n p*(2*arcWidth p+1) := by
    obtain ⟨hl,hw⟩ := hs.2 q hm
    exact (length_encList_le _ _ (fun a h => ha a (hw a h))).trans
      (Nat.mul_le_mul_right _ (hl.trans hk))
  have hr (q : Row) (hm : q ∈ rs) :
      (rowEnc q).length ≤ 1+n p*(2*arcWidth p+1) := by
    cases q with
    | none => simp [rowEnc]
    | some q =>
      have hh := hq q hm
      simp only [rowEnc,encSilentOption_some,List.length_cons]
      omega
  unfold tableWidth
  simpa only [hs.1] using length_encList_le rowEnc rs hr

theorem tableWidth_time : ComputableInPolyTime tableWidth inputEnc encUnary := by
  have a := unary_add' (unary_add' (unary_mul' (const 2) m_time) (const 1)) n_time
  exact unary_mul' n_time
    (unary_add' (unary_mul' (const 2) (unary_add' (const 1)
      (unary_mul' n_time (unary_add' (unary_mul' (const 2) a) (const 1))))) (const 1))

theorem finalTable_time :
    ComputableInPolyTime (fun z : Query => rounds z.1 z.2.2 (n z.1)) queryEnc tableEnc := by
  let z := id' (encIn := queryEnc)
  exact iterateWith (step := step) z.fst' (n_time.comp z.fst')
    (seed_time.comp (z.fst'.prod z.snd'.snd')) step_time
    (tableWidth_time.comp z.fst').polyBounded
    (fun z i h => table_size z.1 i h _ (rounds_shape z.1 z.2.2 i))

theorem shortestRoute_time : ComputableInPolyTime shortestRoute queryEnc rowEnc :=
  listGetDWithInput finalTable_time (snd _ _).fst' none

abbrev shortestEnc := encSilentOption (encProd encRat routeEnc)

theorem shortest_time : ComputableInPolyTime shortest queryEnc shortestEnc := by
  let z := id' (encIn := queryEnc)
  have q := optionGetDWithInput shortestRoute_time (const [])
  have d := routeCost_time.comp (z.fst'.prod q)
  apply ((optionIsSome shortestRoute_time).ite
    ((optionSome (encProd encRat routeEnc)).comp (d.prod q)) (const none)).of_enc_eq
  intro x
  cases h : shortestRoute x <;> simp [shortest,h,Function.comp_apply]

#print axioms shortest_time

end PCTSP.RuntimeMetricInput
