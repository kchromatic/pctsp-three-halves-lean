module

public import PCTSP.RoutingRowsV13

@[expose] public section

/-! Generating the initial routing table and one full relaxation round. -/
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
abbrev Args := Q × ℕ
abbrev argsEnc := encProd encQ encUnary
abbrev RowInput := (Args × Tab) × K
abbrev rowInputEnc := encProd (encProd argsEnc tabEnc) keyEnc

def evaluate (w : ℕ) (f : MultiSolver) (q : Q) (s : ℕ) (tab : Tab) (r : K) :=
  let u := masked q r.1 r.2
  select u (f u) ((prefixList q s).flatMap fun A =>
    (generate w (vertices q,r.2)).map (runPlan w f q tab r A))

def initTable (w : ℕ) (f : MultiSolver) (p : Args) : Tab :=
  (indices w p.1 p.2).map fun r => (r,writeRow (f (masked p.1 r.1 r.2)))

def advance (w : ℕ) (f : MultiSolver) (p : Args) (tab : Tab) : Tab :=
  (indices w p.1 p.2).map fun r => (r,writeRow (evaluate w f p.1 p.2 tab r))

theorem eval_time (w : ℕ) (hf : Timed f) : ComputableInPolyTime
    (fun z : RowInput => evaluate w f z.1.1.1 z.1.1.2 z.1.2 z.2)
    rowInputEnc encB := by
  let z := id' (encIn := rowInputEnc)
  let a := z.fst'.fst'
  let u := masked_time.comp (a.fst'.prod z.snd')
  let g := (generate_time w).comp ((vertices_time.comp a.fst').prod z.snd'.snd')
  let x := id' (encIn := encProd rowInputEnc citiesEnc)
  let p := x.fst'.fst'.fst'.fst'.prod (x.fst'.fst'.snd'.prod (x.fst'.snd'.prod x.snd'))
  let t := over (g.comp x.fst') ((runPlan_time w hf).comp
    ((p.comp (fst _ _)).prod (snd _ _)))
  exact select_time.comp ((u.prod (hf.comp u)).prod (many (prefix_time.comp a) t))

theorem init_time (w : ℕ) (hf : Timed f) :
    ComputableInPolyTime (initTable w f) argsEnc tabEnc := by
  let z := id' (encIn := encProd argsEnc keyEnc)
  let u := masked_time.comp (z.fst'.fst'.prod z.snd')
  exact over (indices_time w) (z.snd'.prod (writeRow_time.comp (hf.comp u)))

theorem advance_time (w : ℕ) (hf : Timed f) :
    ComputableInPolyTime (fun z : Args × Tab => advance w f z.1 z.2)
      (encProd argsEnc tabEnc) tabEnc :=
  over ((indices_time w).comp (fst _ _)) ((snd _ _).prod (writeRow_time.comp (eval_time w hf)))

theorem eval_pack (hd : Split.Metric d) (hf : Matches d w f S)
    (hn : ∀ x, 0 ≤ π x) (prev : List (Entry (Fin N))) (hl : qs.length ≤ w) :
    evaluate w f (pack d π ps) s.val (prev.map row) (flag D,demands qs) =
      out (update (List.finRange N) d s w S π prev D qs) := by
  unfold evaluate update
  have hh : ((prefixList (pack d π ps) s.val).flatMap fun A =>
        (generate w (vertices (pack d π ps),demands qs)).map
          (runPlan w f (pack d π ps) (prev.map row) (flag D,demands qs) A)) =
      ((masks (List.finRange N) d s).flatMap fun A =>
        (plans (List.finRange N) w qs).map (trial π S prev D A)).map out := by
    refine flat_eq prefix_pack (fun A _ => ?_)
    rw [pack_vertices]
    exact over_eq (generate_pack _) (fun _ hp => runPlan_pack hf hn prev hp)
  simp only [masked_pack,hh,hf _ (restrict_nn hn D) _ hl,select_exact hd]

theorem width_keys {r : Key (Fin N)} (hr : r ∈ keys (List.finRange N) d s w) :
    r.2.length ≤ w := words_len (List.mem_product.mp hr).2

theorem init_pack (hf : Matches d w f S) (hn : ∀ x, 0 ≤ π x) :
    initTable w f (pack d π ps,s.val) =
      (rounds (List.finRange N) d s w S π 0).map row := by
  rw [initTable,rounds,table]
  refine over_eq indices_pack ?_
  intro r hr
  simp only [index,row,masked_pack,hf _ (restrict_nn hn r.1) _ (width_keys hr),out_compact,writeRow]

theorem advance_pack (hd : Split.Metric d) (hf : Matches d w f S)
    (hn : ∀ x, 0 ≤ π x) (i : ℕ) :
    advance w f (pack d π ps,s.val) ((rounds (List.finRange N) d s w S π i).map row) =
      (rounds (List.finRange N) d s w S π (i+1)).map row := by
  simp only [advance,rounds,table]
  refine over_eq indices_pack ?_
  intro r hr
  simp only [index,row,eval_pack hd hf hn _ (width_keys hr),out_compact,writeRow]

end PCTSP.RoutingReduction.Tape
