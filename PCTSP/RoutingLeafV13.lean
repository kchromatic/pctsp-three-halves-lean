module

public import PCTSP.RoutingPermuteV13

@[expose] public section

/-! Native leaf evaluations and bounded region guesses. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

open RuntimeMetricTour (runMatrix runMatrix_time)
abbrev TimedGraph (G : GraphAlgo) :=
  ComputableInPolyTime G RuntimeInputV9.inputEnc RuntimePipeline.outputEnc

def blanks (ps : Es) : Bs := ps.map (fun _ => [])
def leaf (G : GraphAlgo) (q : Q) : Bs :=
  let p := q.2.2.2
  let root := (p.headD (0,0)).1
  let ys := (runMatrix G (q.2.1,root,q.2.2.1)).2
  if p.isEmpty then [] else (ys.tail ++ [root]) :: blanks p.tail

theorem blanks_time : ComputableInPolyTime blanks encEs encB :=
  map (const [])

theorem leaf_time (hg : TimedGraph G) : Timed (leaf G) := by
  let z := id' (encIn := encQ)
  let p := z.snd'.snd'.snd'
  let r := (listHeadDWithInput p (const (0,0))).fst'
  let t := (runMatrix_time hg).comp (z.snd'.fst'.prod (r.prod z.snd'.snd'.fst'))
  let x := (listAppend encUnary).comp (((listTail _).comp t.snd').prod (push r (const [])))
  exact ((listIsEmpty' _).comp p).ite (const []) (push x (blanks_time.comp ((listTail _).comp p)))

theorem blanks_pack (ps : List (Fin N × Fin N)) :
    blanks (demands ps) = out (directAnswer ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    exact congrArg ([] :: ·) ih

theorem leaf_pack (hg : Realizes G (packMatrix d) R) (hn : ∀ x, 0 ≤ π x) :
    leaf G (pack d π ps) = out (attach R π ps) := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨a,b⟩ := p
    simp only [leaf,pack,demands,List.map_cons,List.isEmpty_cons,Bool.false_eq_true,ite_false,
      List.headD_cons,edge,List.ofFn_eq_map,(hg π hn a).1,List.tail_cons]
    rw [show blanks (ps.map edge) = _ from blanks_pack ps]
    simp [out,blocks,attach]

theorem bounded_time {α β : Type} {i : α ↪ List Bool} {j : β ↪ List Bool}
    (k : ℕ) {size : α → ℕ} (hs : ComputableInPolyTime size i encUnary)
    {f : ℕ → α → β} (hf : ∀ n, ComputableInPolyTime (f n) i j) :
    ComputableInPolyTime (fun x => f (min (size x) k) x) i j := by
  induction k with
  | zero => simpa using hf 0
  | succ k ih =>
    have he : (fun x => f (min (size x) (k+1)) x) =
        (fun x => if k < size x then f (k+1) x else f (min (size x) k) x) := by
      funext x; split <;> congr 1 <;> omega
    rw [he]
    exact (unary_lt' (const k) hs).ite_decide (hf _) ih

abbrev guessEnc := encProd (encProd encEs encEs) (encProd citiesEnc encE)
def guess (p : Guess (Fin N)) : Guess ℕ :=
  ((demands p.1.1,demands p.1.2),(p.2.1.map Fin.val,edge p.2.2))

def choices (k h : ℕ) (q : Q) := guesses (vertices q) (min q.2.2.2.length k) h

theorem choices_time (k h : ℕ) :
    ComputableInPolyTime (choices k h) encQ (encList guessEnc) := by
  refine bounded_time k (length_list' (id' (encIn := encQ)).snd'.snd'.snd')
    (f := fun m q => guesses (vertices q) m h) ?_
  intro m
  let es := cross vertices_time vertices_time
  let ws := (words_time encE m).comp es
  exact cross (cross ws ws) (cross ((words_time encUnary (m*(h+2))).comp vertices_time) es)

theorem choices_pack (hl : ps.length ≤ k) :
    choices k h (pack d π ps) =
      (guesses (List.finRange N) ps.length h).map guess := by
  rw [choices,pack_vertices]
  simp only [pack,demands,List.length_map,min_eq_left hl,guesses,product_map,words_map]
  rfl

end PCTSP.RoutingReduction.Tape
