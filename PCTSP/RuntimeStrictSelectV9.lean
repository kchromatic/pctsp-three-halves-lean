module

public import PCTSP.RuntimeStrictBudgetV9
public import PCTSP.RuntimeEulerBridgeV8

@[expose] public section

/-! Exact machine-time native comparison of the two strict-transfer candidates.
The strengthened metric rounder is an explicit supplied algorithm; only its
composition with the native PCTSP-specific steps is certified here. -/
namespace PCTSP.RuntimeStrictBudget
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
set_option maxHeartbeats 1500000
abbrev Output := RuntimePipeline.Output
abbrev outputEnc := RuntimePipeline.outputEnc

def asRats (ns : List ℕ) : List ℚ := ns.map fun (j : ℕ) => (j : ℚ)

theorem asRats_time : ComputableInPolyTime asRats RuntimeEuler.multiplicityEnc ratListEnc :=
  ComputableInPolyTime.map (rat_natCast.comp unary_to_binary)

def obj (p : Input) (q : Output) : ℚ :=
  ratDot (RuntimeInputV9.costs p) (asRats q.2.2.1) +
    maskedSum (maskDiff (fullMask (RuntimeInputV9.n p)) q.2.1) (RuntimeInputV9.prizes p)

theorem obj_time : ComputableInPolyTime (fun z : Input × Output => obj z.1 z.2)
    (encProd inputEnc outputEnc) encRat := by
  let p := fst inputEnc outputEnc
  let q := snd inputEnc outputEnc
  have travel := ratDot_time.comp ((RuntimeInputV9.costs_time.comp p).prod (asRats_time.comp q.snd'.snd'.fst'))
  have missed := maskDiff_time.comp
    ((fullMask_time.comp (RuntimeInputV9.n_time.comp p)).prod q.snd'.fst')
  exact rat_add' travel (maskedSum_time.comp (missed.prod (RuntimeInputV9.prizes_time.comp p)))

theorem asRats_packN {E : Type} {m : ℕ} (k : E ≃ Fin m) (n : E → ℕ) :
    asRats (RuntimeEuler.packN k n) = values k (counts n) := by
  unfold asRats RuntimeEuler.packN values RuntimeActiveData.costList counts
  rw [List.map_ofFn]
  rfl

theorem obj_spec {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {nv ne : ℕ} (v : V ≃ Fin nv) (k : E ≃ Fin ne) (p : Input)
    (c : E → ℚ) (π : V → ℚ) (W : Finset V) (n : E → ℕ) (route : RuntimeEuler.Route)
    (hc : RuntimeInputV9.costs p = values k c) (hp : RuntimeInputV9.prizes p = values v π)
    (hn : RuntimeInputV9.n p = nv) (ok : Bool) :
    obj p (ok,(mask v W,(RuntimeEuler.packN k n,route))) = value c π W n := by
  unfold obj
  rw [hc,hp,hn,asRats_packN,ratDot_values,fullMask_mask v,maskDiff_mask,maskedSum_mask]
  unfold value mass
  congr 1
  rw [show (univ : Finset V) \ W = univ.filter (fun a => a ∉ W) from by ext a; simp, sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases h : a ∈ W <;> simp [h]

/-- Only use a failed-status candidate if both candidates fail; otherwise
compare exact rational costs. -/
def choose (p : Input) (a b : Output) : Output :=
  if b.1 && (!a.1 || decide (obj p b < obj p a)) then b else a

theorem choose_time : ComputableInPolyTime (fun z : Input × (Output × Output) => choose z.1 z.2.1 z.2.2)
    (encProd inputEnc (encProd outputEnc outputEnc)) outputEnc := by
  let p := fst inputEnc (encProd outputEnc outputEnc)
  let a := (snd inputEnc (encProd outputEnc outputEnc)).fst'
  let b := (snd inputEnc (encProd outputEnc outputEnc)).snd'
  have test := bool_and' b.fst' (bool_or' (bool_not.comp a.fst')
    (rat_lt' (obj_time.comp (p.prod b)) (obj_time.comp (p.prod a))))
  exact test.ite b a

theorem choose_eq (p : Input) (a b : Output) :
    choose p a b = a ∨ choose p a b = b := by
  unfold choose
  split <;> simp

theorem choose_cost (p : Input) (a b : Output) (ha : a.1 = true) (hb : b.1 = true) :
    obj p (choose p a b) = min (obj p a) (obj p b) := by
  unfold choose
  by_cases h : obj p b < obj p a
  · simp [ha,hb,h,min_eq_right h.le]
  · simp [ha,hb,h,min_eq_left (le_of_not_gt h)]

/-- Complete raw composition assuming only an algorithm for the independent
strengthened metric-TSP branch and its polynomial runtime. -/
def runWithMetric (K : RuntimeJoinInput.KBound) (η : ℚ) (metric : MetricInput → Output)
    (p : Input) : Output :=
  choose p (run K η p) (metric (metricTape η p))

theorem chooseWith_time {a b : Input → Output}
    (ha : ComputableInPolyTime a inputEnc outputEnc) (hb : ComputableInPolyTime b inputEnc outputEnc) :
    ComputableInPolyTime (fun p => choose p (a p) (b p)) inputEnc outputEnc := by
  have hab : ComputableInPolyTime (fun x => (a x,b x)) inputEnc (encProd outputEnc outputEnc) := ha.prod hb
  have hp : ComputableInPolyTime (fun x => (x,(a x,b x))) inputEnc
      (encProd inputEnc (encProd outputEnc outputEnc)) := (id' (encIn := inputEnc)).prod hab
  exact (choose_time.comp hp).of_enc_eq (fun _ => rfl)

theorem runWithMetric_time (K : RuntimeJoinInput.KBound) (η : ℚ)
    {metric : MetricInput → Output} (hm : ComputableInPolyTime metric metricEnc outputEnc) :
    ComputableInPolyTime (runWithMetric K η metric) inputEnc outputEnc := by
  unfold runWithMetric
  have t : ComputableInPolyTime (metric ∘ metricTape η) inputEnc outputEnc := hm.comp (metricTape_time η)
  exact chooseWith_time (a := run K η) (b := metric ∘ metricTape η) (run_time K η) t

/-- Arithmetic transfer for the actual cheaper raw output. The hypotheses
on the two costs are exactly the pointwise two-budget PCTSP and metric
branch estimates; the output is one of these two actual routes. -/
theorem choose_strict {η L P Q : ℚ} (p : Input) (a b : Output)
    (hη : 0 < η) (hη' : η < 1) (hP : 0 ≤ P) (hQ : Q ≤ P)
    (haok : a.1 = true) (hbok : b.1 = true)
    (ha : obj p a ≤ 3/2 * (L+P) - η/(1+η)*Q)
    (hb : obj p b ≤ (3/2 - η/2)*L + Q/η) :
    (choose p a b = a ∨ choose p a b = b) ∧
    obj p (choose p a b) ≤ (3/2-(2*η)^3/16)*(L+P) := by
  refine ⟨choose_eq p a b,?_⟩
  rw [choose_cost p a b haok hbok]
  exact TwoBudgets.combine hη hη' hP hQ ha hb

#print axioms obj_spec
#print axioms choose_strict
#print axioms runWithMetric_time
end PCTSP.RuntimeStrictBudget
