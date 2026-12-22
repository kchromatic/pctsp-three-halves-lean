module

public import PCTSP.RoutingParametersV13

@[expose] public section

/-! Composition across all starts and all approximation-improvement
iterations. For fixed error and terminal bound the recursion depths are
constants independent of the matrix size and of the input bit widths. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

abbrev Suite := ℕ → MultiSolver
def Fast (B : Suite) := ∀ k, Timed (B k)
def Sim (d : Fin N → Fin N → ℚ) (B : Suite) (F : Family (Fin N)) :=
  ∀ k, Matches d k (B k) (F k)

variable {B : Suite}

def runScan (h : ℕ) (B : Suite) : ℕ → ℕ → ParamAlgo
  | 0,k => fun _ => B k
  | i+1,k => fun vs q =>
    if vs.isEmpty then B k q else
      runPass (k+2*h) (runScan h B i (k+2*h) vs.tail) (q,vs.headD 0)

theorem scan_time (h i k : ℕ) (hb : Fast B) : ParamTimed (runScan h B i k) := by
  induction i generalizing k with
  | zero => exact (hb k).comp (snd _ _)
  | succ i ih =>
    let z := id' (encIn := ptInput)
    let t := (listTail _).comp z.fst'
    let u := z.snd'.prod (listHeadDWithInput z.fst' (const 0))
    let l := (pass_param (k+2*h) (ih (k+2*h))).comp (t.prod u)
    exact ((listIsEmpty' _).comp z.fst').ite ((hb k).comp z.snd') l

theorem scan_pack (hd : Split.Metric d) (hb : Sim d B F)
    {vs : List (Fin N)} {i : ℕ} (hi : vs.length ≤ i) (k h : ℕ) :
    Matches d k (runScan h B i k (vs.map Fin.val)) (scan (List.finRange N) d h F vs k) := by
  induction i generalizing k vs with
  | zero =>
    simp at hi
    subst vs
    exact hb k
  | succ i ih =>
    cases vs with
    | nil => exact hb k
    | cons s vs =>
      intro π hn ps _
      exact runPass_pack hd (ih (vs := vs) (by simpa using hi) (k+2*h)) hn

def dynamicRun (h : ℕ) (B : Suite) : Suite := fun k q =>
  runScan h B k k (q.2.2.2.map Prod.fst) q

theorem dynamic_time (h : ℕ) (hb : Fast B) : Fast (dynamicRun h B) := by
  intro k
  let z := id' (encIn := encQ)
  exact (scan_time h k k hb).comp (((map (fst _ _)).comp z.snd'.snd'.snd').prod z)

theorem dynamic_pack (h : ℕ) (hd : Split.Metric d) (hb : Sim d B F) :
    Sim d (dynamicRun h B) (dynamic (List.finRange N) d h F) := by
  intro k π hn ps hl
  have he : (demands ps).map Prod.fst = (ps.map Prod.fst).map Fin.val := by
    simp [demands,edge,List.map_map,Function.comp_def]
  change runScan h B k k ((demands ps).map Prod.fst) _ = _
  rw [he]
  exact scan_pack hd hb (vs := ps.map Prod.fst) (by simpa using hl : (ps.map Prod.fst).length ≤ k)
    k h π hn ps hl

def takeBest (a b : MultiSolver) : MultiSolver := fun q =>
  if price q (a q) ≤ price q (b q) then a q else b q

theorem takeBest_time {a b : MultiSolver} (ha : Timed a) (hb : Timed b) :
    Timed (takeBest a b) :=
  (rat_le' (price_time.comp (id'.prod ha)) (price_time.comp (id'.prod hb))).ite_decide ha hb

def iterateRun (G : GraphAlgo) (η : ℚ) : ℕ → Suite
  | 0 => fun k => basicRun G k (limit η k) k
  | i+1 => fun k =>
    takeBest (basicRun G k (limit η k) k) (dynamicRun (limit η k) (iterateRun G η i) k)

theorem iterate_time (hg : TimedGraph G) (η : ℚ) (i : ℕ) : Fast (iterateRun G η i) := by
  induction i with
  | zero => exact fun k => basic_time hg _ _ _
  | succ i ih =>
    exact fun k => takeBest_time (basic_time hg k _ _) (dynamic_time _ ih k)

theorem iterate_pack (hd : Split.Metric d) (hg : Realizes G (packMatrix d) R) (η : ℚ) (i : ℕ) :
    Sim d (iterateRun G η i) (iterateFamily (List.finRange N) d η R i) := by
  induction i with
  | zero => exact fun k => basic_pack hd hg k _ _
  | succ i ih =>
    intro k π hn ps hl
    simp only [iterateRun,iterateFamily,improve,first,takeBest,cheaper]
    rw [basic_pack hd hg k _ _ π hn ps hl,dynamic_pack _ hd ih k π hn ps hl,
      price_exact hd,price_exact hd]
    exact (apply_ite (@out N ps) _ _ _).symm

end PCTSP.RoutingReduction.Tape
