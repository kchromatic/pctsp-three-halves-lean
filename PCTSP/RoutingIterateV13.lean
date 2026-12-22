module

public import PCTSP.RoutingSizeV13

@[expose] public section

/-! Guards bound malformed tapes as well. On every valid packing all
rounds, including intermediate tables, agree with the unguarded recurrence. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

variable {f : MultiSolver}

def checkTable (w : ℕ) (p : Args) (xs : Tab) : Tab :=
  if (tabEnc xs).length ≤ budget w p then xs else []

def seedTable (w : ℕ) (f : MultiSolver) (p : Args) :=
  checkTable w p (initTable w f p)

def advanceTable (w : ℕ) (f : MultiSolver) (p : Args) (xs : Tab) :=
  checkTable w p (advance w f p xs)

def build (w : ℕ) (f : MultiSolver) (p : Args) :=
  (advanceTable w f p)^[p.1.1] (seedTable w f p)

theorem check_time (w : ℕ) :
    ComputableInPolyTime (fun z : Args × Tab => checkTable w z.1 z.2)
      (encProd argsEnc tabEnc) tabEnc := by
  let z := id' (encIn := encProd argsEnc tabEnc)
  exact (unary_le' ((encoding_length tabEnc).comp z.snd') ((budget_time w).comp z.fst')).ite_decide
    z.snd' (const [])

theorem check_bound (w : ℕ) (p : Args) (xs : Tab) :
    (tabEnc (checkTable w p xs)).length ≤ budget w p := by
  unfold checkTable
  split
  · assumption
  · exact Nat.zero_le _

theorem build_time (w : ℕ) (hf : Timed f) :
    ComputableInPolyTime (build w f) argsEnc tabEnc := by
  refine iterateWith (step := advanceTable w f) (init := seedTable w f)
    (id' (encIn := argsEnc)) (fst _ _).fst'
    ((check_time w).comp (id'.prod (init_time w hf)))
    ((check_time w).comp ((fst _ _).prod (advance_time w hf)))
    (budget_time w).polyBounded ?_
  intro p i _
  cases i with
  | zero => exact check_bound _ _ _
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact check_bound _ _ _

theorem build_pack (hd : Split.Metric d) (hf : Matches d w f S)
    (hn : ∀ x, 0 ≤ π x) (i : ℕ) :
    (advanceTable w f (pack d π ps,s.val))^[i] (seedTable w f (pack d π ps,s.val)) =
      (rounds (List.finRange N) d s w S π i).map row := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply,seedTable,init_pack hf hn,checkTable]
    exact ite_eq_left (rounds_size 0)
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,advanceTable,advance_pack hd hf hn,checkTable]
    exact ite_eq_left (rounds_size _)

def runPass (w : ℕ) (f : MultiSolver) (p : Args) : Bs :=
  fetch (build w f p) (vertices p.1,p.1.2.2.2)

theorem runPass_time (w : ℕ) (hf : Timed f) :
    ComputableInPolyTime (runPass w f) argsEnc encB := by
  let x := id' (encIn := argsEnc)
  exact fetch_time.comp ((build_time w hf).prod ((vertices_time.comp x.fst').prod
    x.fst'.snd'.snd'.snd'))

theorem runPass_pack (hd : Split.Metric d) (hf : Matches d w f S)
    (hn : ∀ x, 0 ≤ π x) :
    runPass w f (pack d π ps,s.val) =
      out (pass (List.finRange N) d s w S π ps) := by
  have he : vertices (pack d π ps) = flag Finset.univ := full_flag.symm
  unfold runPass build
  simp only [he,build_pack hd hf hn]
  rw [pass,cell,Fintype.card_fin]
  exact fetch_pack (D := Finset.univ) (ps := ps) (rounds (List.finRange N) d s w S π N)

end PCTSP.RoutingReduction.Tape
