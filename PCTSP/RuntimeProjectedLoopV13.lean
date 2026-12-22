module

public import PCTSP.RuntimeProjectedStepV13

@[expose] public section

/-! The two bounded price loops. A phase with N positive makes one
initial call and N-1 new calls. Only the gap exponent is stored. -/
namespace PCTSP.RuntimeProjected
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDirection (Params paramsEnc)
open ProjectedBoxV12
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

abbrev Pair := Cell × Cell
abbrev pairEnc := encProd cellEnc cellEnc
abbrev Outer := Cell × ℕ
abbrev outerEnc := encProd cellEnc encUnary
abbrev phaseEnc := encProd taskEnc ratListEnc

def beginPhase (f : Oracle) (x : Task × List ℚ) : Pair :=
  let s := query f x.1.1 x.2
  (s,s)
def advance (f : Oracle) (t : Task) (s : Pair) : Pair :=
  let r := query f t.1 (change t s.1)
  (r,if objective t.1 s.2 ≤ objective t.1 r then r else s.2)
def inner (f : Oracle) (x : Task × List ℚ) : Pair :=
  (advance f x.1)^[rounds x.1.1 - 1] (beginPhase f x)

def initial (a : Params) : Outer :=
  ((List.replicate (rows a) 0,List.replicate (edges a) false),start a)
def nextPhase (f : Oracle) (a : Params) (s : Outer) : Outer :=
  ((inner f ((a,s.2),s.1.1)).2,s.2-1)
def outer (f : Oracle) (a : Params) : Outer :=
  (nextPhase f a)^[start a + 1] (initial a)
def value (f : Oracle) (a : Params) : ℕ :=
  if rows a = 0 then ceilNat (maskedSum (f (ordinary a a.1.2.2.1)) a.1.2.2.1)
  else ceilNat (objective a (outer f a).1)

variable {f : Oracle}

theorem query_bound (a : Params) (p : List ℚ) :
    (cellEnc (query f a p)).length ≤ cap a := by
  simp only [query]
  split
  · assumption
  · change 1 ≤ cap a
    unfold cap
    omega

theorem inner_bound (x : Task × List ℚ) (i : ℕ) :
    let b := (advance f x.1)^[i] (beginPhase f x)
    (cellEnc b.1).length ≤ cap x.1.1 ∧ (cellEnc b.2).length ≤ cap x.1.1 := by
  induction i with
  | zero => exact ⟨query_bound _ _,query_bound _ _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp only [advance]
    refine ⟨query_bound _ _,?_⟩
    split
    · exact query_bound _ _
    · exact ih.2

theorem beginPhase_time (hf : Timed f) : ComputableInPolyTime (beginPhase f) phaseEnc pairEnc := by
  let x := id' (encIn := phaseEnc)
  let q := (query_time hf).comp (x.fst'.fst'.prod x.snd')
  exact q.prod q
theorem advance_time (hf : Timed f) : ComputableInPolyTime
    (fun x : Task × Pair => advance f x.1 x.2) (encProd taskEnc pairEnc) pairEnc := by
  let x := id' (encIn := encProd taskEnc pairEnc)
  let a := x.fst'.fst'
  let r := (query_time hf).comp (a.prod (change_time.comp (x.fst'.prod x.snd'.fst')))
  let t := rat_le' (objective_time.comp (a.prod x.snd'.snd')) (objective_time.comp (a.prod r))
  exact r.prod (t.ite_decide r x.snd'.snd')
theorem inner_time (hf : Timed f) : ComputableInPolyTime (inner f) phaseEnc pairEnc := by
  let x := id' (encIn := phaseEnc)
  let c := cap_time.comp x.fst'.fst'
  let h := unary_add' (unary_mul' (const 3) c) (const 1)
  refine iterateWith (step := advance f) x.fst' (unary_sub' (rounds_time.comp x.fst'.fst') (const 1))
    (beginPhase_time hf) (advance_time hf) h.polyBounded ?_
  intro p i _
  obtain ⟨hc,hb⟩ := inner_bound (f := f) p i
  simp only [pairEnc,length_encProd,Function.comp_apply] at hc hb ⊢
  omega

theorem initial_time : ComputableInPolyTime initial paramsEnc outerEnc :=
  ((replicate rows_time (const (encOut := encRat) 0)).prod
    (replicate edges_time (const (encOut := encBool) false))).prod start_time
theorem nextPhase_time (hf : Timed f) : ComputableInPolyTime
    (fun x : Params × Outer => nextPhase f x.1 x.2) (encProd paramsEnc outerEnc) outerEnc := by
  let x := id' (encIn := encProd paramsEnc outerEnc)
  let s := (inner_time hf).comp ((x.fst'.prod x.snd'.snd').prod x.snd'.fst'.fst')
  exact s.snd'.prod (unary_sub' x.snd'.snd' (const 1))

theorem outer_bound (a : Params) (i : ℕ) :
    (outerEnc ((nextPhase f a)^[i] (initial a))).length ≤
      (outerEnc (initial a)).length + 2 * cap a := by
  have he : ∀ j, ((nextPhase f a)^[j] (initial a)).2 ≤ start a := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (Nat.sub_le _ 1).trans ih
  cases i with
  | zero => exact Nat.le_add_right _ _
  | succ j =>
    have hn := he (j+1)
    have hc : (cellEnc ((nextPhase f a)^[j+1] (initial a)).1).length ≤ cap a := by
      rw [Function.iterate_succ_apply']
      exact (inner_bound (f := f) ((a,((nextPhase f a)^[j] (initial a)).2),
        ((nextPhase f a)^[j] (initial a)).1.1) (rounds a - 1)).2
    have h₀ : (initial a).2 = start a := rfl
    simp only [outerEnc,length_encProd,encUnary_apply,List.length_replicate] at hc ⊢
    omega

theorem outer_time (hf : Timed f) : ComputableInPolyTime (outer f) paramsEnc outerEnc := by
  let h := unary_add' ((encoding_length outerEnc).comp initial_time) (unary_mul' (const 2) cap_time)
  exact iterateWith (step := nextPhase f) id' (unary_succ.comp start_time) initial_time
    (nextPhase_time hf) h.polyBounded (fun a i _ => outer_bound a i)

theorem value_time (hf : Timed f) : ComputableInPolyTime (value f) paramsEnc encNat := by
  let x := id' (encIn := paramsEnc)
  let l := x.fst'.snd'.snd'.fst'
  let j := hf.comp (ordinary_time.comp (x.prod l))
  let p := maskedSum_time.comp (j.prod l)
  let q := objective_time.comp (x.prod (outer_time hf).fst')
  exact (rows_time.decide_eq' (const 0)).ite_decide (ceil_time.comp p) (ceil_time.comp q)

end PCTSP.RuntimeProjected
