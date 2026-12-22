module

public import PCTSP.RuntimeMetricTourV9
public import PCTSP.RuntimeOrderedV10
public import PCTSP.RuntimeMetricOutputCompleteV10

@[expose] public section

/-! Native metric shortcutting of the actual encoded PCTSP route.
The root is retained as the first city. All visited vertices, and hence
all penalties, are preserved; the new cycle costs no more. -/
namespace PCTSP.RuntimeMetricTour
open Finset Model Ordered
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 1500000

def simpleList {V E : Type} [DecidableEq V] (r : V) (route : List (E × V)) : List V :=
  r :: ((route.map Prod.snd).filter fun a => decide (a ≠ r)).dedup

abbrev shortcutEnc := encProd encUnary RuntimeEuler.routeEnc
abbrev citiesEnc := RuntimeOrdered.citiesEnc

def shortcutRaw (x : ℕ × RuntimeEuler.Route) : List ℕ := simpleList x.1 x.2

theorem shortcutRaw_time : ComputableInPolyTime shortcutRaw shortcutEnc citiesEnc := by
  let x := id' (encIn := shortcutEnc)
  have arr := (map (snd encUnary encUnary)).comp x.snd'
  let t := id' (encIn := encProd shortcutEnc encUnary)
  have htest : ComputableInPolyTime (fun z : (ℕ × RuntimeEuler.Route) × ℕ => decide (z.2 ≠ z.1.1)) (encProd shortcutEnc encUnary) encBool := by
    apply (bool_not.comp (t.snd'.decide_eq' t.fst'.fst')).of_enc_eq
    intro z
    simp [Function.comp_def]
  have filt := filterWithInput (test := fun (z : ℕ × RuntimeEuler.Route) a => decide (a ≠ z.1)) arr htest
  have h := (ComputableInPolyTime.cons encUnary).comp (x.fst'.prod (dedup filt))
  apply h.of_enc_eq
  intro p
  simp [shortcutRaw,simpleList]

theorem simpleList_map {V E V' E' : Type} [DecidableEq V] [DecidableEq V']
    (f : V → V') (g : E → E') (hf : Function.Injective f)
    (r : V) (p : List (E × V)) :
    simpleList (f r) (p.map fun a => (g a.1,f a.2)) = (simpleList r p).map f := by
  unfold simpleList
  simp only [List.map_cons]
  congr 1
  have ha : (p.map fun a => (g a.1,f a.2)).map Prod.snd = (p.map Prod.snd).map f := by
    simp [List.map_map,Function.comp_def]
  rw [ha]
  have hfil : ((p.map Prod.snd).map f).filter (fun a => decide (a ≠ f r)) =
      ((p.map Prod.snd).filter fun a => decide (a ≠ r)).map f := by
    induction (p.map Prod.snd) with
    | nil => rfl
    | cons a xs ih =>
      have he : f a ≠ f r ↔ a ≠ r := by constructor <;> intro h hh <;> exact h (by first | exact congrArg f hh | exact hf hh)
      by_cases hr : a = r
      · simp [hr]; simpa using ih
      · simp [hr,he]; simpa using ih
  rw [hfil,List.dedup_map_of_injective hf]

theorem simpleList_sublist {V E : Type} [DecidableEq V] (r : V) (p : List (E × V)) :
    (simpleList r p).Sublist (r :: p.map Prod.snd) := by
  unfold simpleList
  exact ((List.dedup_sublist _).trans List.filter_sublist).cons_cons r

theorem simpleList_nodup {V E : Type} [DecidableEq V] (r : V) (p : List (E × V)) :
    (simpleList r p).Nodup := by
  simp [simpleList,List.nodup_dedup]

theorem simpleList_visits {V E : Type} [DecidableEq V] (r : V) (p : ExecutableEulerV8.Route V E) :
    (simpleList r p).toFinset = ExecutableEulerV8.visits r p := by
  have he (v : V) : v ∈ ExecutableEulerV8.visits r p ↔ v = r ∨ v ∈ p.map Prod.snd := by
    induction p generalizing r with
    | nil => simp [ExecutableEulerV8.visits]
    | cons a p ih =>
      obtain ⟨e,w⟩ := a
      simp only [ExecutableEulerV8.visits,mem_insert,ih,List.map_cons,List.mem_cons]
  ext v
  rw [he]
  simp only [simpleList,List.mem_toFinset,List.mem_cons,List.mem_dedup,List.mem_filter,decide_eq_true_eq]
  tauto

section Typed
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} (lab : E ≃ (V × V))
variable (ha : ∀ a, (lab a).1 = g.a a) (hb : ∀ a, (lab a).2 = g.b a)

include ha hb in
/-- Record all arrivals, with the final endpoint included as an idle
leg. This trace has exactly the original relabelled edge multiplicities. -/
theorem arrivalTrace (r : V) (p : ExecutableEulerV8.Route V E)
    (h : ExecutableEulerV8.Valid g r p) :
    Trace (pairs V) r (ExecutableEulerV8.finish r p) (r::p.map Prod.snd)
      (relabel lab (ExecutableEulerV8.counts p)) := by
  induction p generalizing r with
  | nil =>
    have hz : relabel lab (0 : E → ℕ) = 0 := by funext a; rfl
    simpa only [ExecutableEulerV8.finish,ExecutableEulerV8.counts,hz,List.map_nil] using (Trace.nil (g := pairs V) r).pause
  | cons a p ih =>
    obtain ⟨e,w⟩ := a
    have hh : Adj (pairs V) (lab e) r w := by
      simpa only [Adj,pairs,ha,hb] using h.1
    have ht := ih w h.2
    have hx : relabel lab (unitEdge e + ExecutableEulerV8.counts p) =
        unitEdge (lab e) + relabel lab (ExecutableEulerV8.counts p) := by
      funext a
      obtain ⟨e',rfl⟩ := lab.surjective a
      simp [relabel,unitEdge]
    simp only [List.map_cons,ExecutableEulerV8.finish,ExecutableEulerV8.counts,hx]
    exact Trace.cons (Leg.move hh) ht
end Typed

/-- Native shortcut postprocessing can be applied to ANY PCTSP machine
with a verified actual route. It retains a real-LP comparison, not
merely the integral approximation. -/
def runShortcut (A : RuntimeInputV9.Input → RuntimePipeline.Output)
    (p : RuntimeInputV9.Input) : Bool × List ℕ :=
  let q := A p
  (q.1,shortcutRaw (RuntimeInputV9.root p,q.2.2.2))

abbrev shortcutOutputEnc := encProd encBool citiesEnc

theorem runShortcut_time {A : RuntimeInputV9.Input → RuntimePipeline.Output}
    (ht : ComputableInPolyTime A RuntimeInputV9.inputEnc RuntimePipeline.outputEnc) :
    ComputableInPolyTime (runShortcut A) RuntimeInputV9.inputEnc shortcutOutputEnc :=
  ht.fst'.prod (shortcutRaw_time.comp ((id' (encIn := RuntimeInputV9.inputEnc)).snd'.fst'.prod ht.snd'.snd'.snd'))

variable (p : RuntimeInputV9.Input) (h : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "c" => RuntimeInputV9.typedCost p
local notation "π" => RuntimeInputV9.typedPrize p

theorem runShortcut_spec {A : RuntimeInputV9.Input → RuntimePipeline.Output}
    {d : V → V → ℚ} (hm : PairMetric p h d) {ρ : ℚ}
    (hq : RuntimePipeline.Correct p h (A p) ρ) :
    ∃ (W : Finset V) (ys : List V) (m : V × V → ℕ),
      runShortcut A p = (true,(r::ys).map Fin.val) ∧
      Trace (pairs V) r r (r::ys) m ∧ (r::ys).Nodup ∧ (r::ys).toFinset = W ∧
      (∀ x y, RealFeasible g r x y → (value (pairCost d) π W m : ℝ) ≤
        (ρ:ℝ) * realLP c π y x) ∧
      (∀ U j, Simple r [] U j → value (pairCost d) π W m ≤ ρ * value (pairCost d) π U j) := by
  obtain ⟨W,n,route,hroute,hwalk,hreal,hbound⟩ := hq
  obtain ⟨hraw,hv,hclosed,hvis,hcounts⟩ := hroute
  have ht := arrivalTrace hm.lab hm.endsA hm.endsB r route hv
  rw [hclosed,hcounts] at ht
  obtain ⟨m,hs,hcost⟩ := Ordered.shortcut hm.metric ht (simpleList_sublist r route)
  let ys := ((route.map Prod.snd).filter fun a => decide (a ≠ r)).dedup
  have hsl : simpleList r route = r::ys := rfl
  rw [hsl] at hs hcost
  simp only [List.headD_cons,hm.metric.self,zero_add] at hs hcost
  have hnd := simpleList_nodup r route
  rw [hsl] at hnd
  have hW := simpleList_visits r route
  rw [hsl,hvis] at hW
  have he := value_relabel hm.lab c (pairCost d) π hm.costs W n
  have hshort : value (pairCost d) π W m ≤ value c π W n :=
    (Ordered.value_le_of_travel hcost π W).trans he.le
  refine ⟨W,ys,m,?_,hs,hnd,hW,?_,?_⟩
  · unfold runShortcut
    rw [hraw]
    change (true,shortcutRaw ((r).val,RuntimeEuler.packRoute (Equiv.refl V) (Equiv.refl E) route)) = _
    rw [show shortcutRaw ((r).val,RuntimeEuler.packRoute (Equiv.refl V) (Equiv.refl E) route) =
        (simpleList r route).map Fin.val by
      exact simpleList_map Fin.val Fin.val Fin.val_injective r route,hsl]
  · intro x y hf
    exact (by exact_mod_cast hshort : (value (pairCost d) π W m : ℝ) ≤ value c π W n).trans (hreal x y hf)
  · intro U j hsimple
    have hw' : Walk (pairs V) r r U j := (Ordered.concatenate hsimple.paths).walk
    have ha : ∀ b : V × V, (g).a (hm.lab.symm b) = (pairs V).a b := by
      intro b
      rw [← hm.endsA (hm.lab.symm b),Equiv.apply_symm_apply]
      rfl
    have hb : ∀ b : V × V, (g).b (hm.lab.symm b) = (pairs V).b b := by
      intro b
      rw [← hm.endsB (hm.lab.symm b),Equiv.apply_symm_apply]
      rfl
    have hc : ∀ b : V × V, c (hm.lab.symm b) = pairCost d b := by
      intro b
      rw [← hm.costs (hm.lab.symm b),Equiv.apply_symm_apply]
    have hw := walk_relabel hm.lab.symm ha hb hw'
    have hval := value_relabel hm.lab.symm (pairCost d) c π hc U j
    exact hshort.trans ((hbound U _ hw).trans (by rw [hval]))

/-- Unconditional deterministic polynomial-time metric 3/2 endpoint,
with an actual simple cyclic city list and the original real-LP bound. -/
theorem uniform_simple_three_halves :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime (runShortcut (RuntimePipeline.run K))
        RuntimeInputV9.inputEnc shortcutOutputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p) (d : Fin (RuntimeInputV9.n p) → Fin (RuntimeInputV9.n p) → ℚ),
        PairMetric p h d →
        ∃ (W : Finset (Fin (RuntimeInputV9.n p))) (ys : List (Fin (RuntimeInputV9.n p)))
          (m : Fin (RuntimeInputV9.n p) × Fin (RuntimeInputV9.n p) → ℕ),
          runShortcut (RuntimePipeline.run K) p = (true,((RuntimeInputV9.typedRoot p h)::ys).map Fin.val) ∧
          Trace (pairs _) (RuntimeInputV9.typedRoot p h) (RuntimeInputV9.typedRoot p h)
            ((RuntimeInputV9.typedRoot p h)::ys) m ∧
          ((RuntimeInputV9.typedRoot p h)::ys).Nodup ∧ ((RuntimeInputV9.typedRoot p h)::ys).toFinset = W ∧
          (∀ x y, RealFeasible (RuntimeInputV9.typedGraph p h) (RuntimeInputV9.typedRoot p h) x y →
            (value (pairCost d) (RuntimeInputV9.typedPrize p) W m : ℝ) ≤
            (3/2 : ℝ) * realLP (RuntimeInputV9.typedCost p) (RuntimeInputV9.typedPrize p) y x) ∧
          (∀ U j, Simple (RuntimeInputV9.typedRoot p h) [] U j →
            value (pairCost d) (RuntimeInputV9.typedPrize p) W m ≤
              (3/2) * value (pairCost d) (RuntimeInputV9.typedPrize p) U j) := by
  obtain ⟨K,ht,hc⟩ := RuntimePipeline.uniform_three_halves
  refine ⟨K,runShortcut_time ht,?_⟩
  intro p h d hm
  obtain ⟨W,ys,m,hr,htrace,hnd,hvis,hreal,hint⟩ := runShortcut_spec p h hm (hc p h hm.connected)
  exact ⟨W,ys,m,hr,htrace,hnd,hvis,by simpa using hreal,hint⟩

#print axioms uniform_simple_three_halves

#print axioms runShortcut_time
#print axioms runShortcut_spec
end PCTSP.RuntimeMetricTour
