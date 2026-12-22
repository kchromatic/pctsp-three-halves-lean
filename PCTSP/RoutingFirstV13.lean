module

public import PCTSP.RoutingLeafV13

@[expose] public section

/-! A timed implementation of the recursive separated-region candidate. -/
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

def split (k : ℕ) (f : MultiSolver) (q : Q) (g : Guess ℕ) : Bs :=
  let ab := g.1.1 ++ g.1.2
  if permTest q.2.2.2 ab then
    let A := zone q g.2.1 g.2.2
    let l := f (masked q A g.1.1)
    let r := f (masked q (minus q A) g.1.2)
    arrange k (q.2.2.2,ab,l ++ r)
  else blanks q.2.2.2

theorem split_time (k : ℕ) (hf : Timed f) :
    ComputableInPolyTime (fun z : Q × Guess ℕ => split k f z.1 z.2)
      (encProd encQ guessEnc) encB := by
  let z := id' (encIn := encProd encQ guessEnc)
  let p := z.fst'.snd'.snd'.snd'
  let u := z.snd'.fst'
  let ab := (listAppend encE).comp u
  let A := zone_time.comp (z.fst'.prod z.snd'.snd')
  let B := minus_time.comp (z.fst'.prod A)
  let l := hf.comp (masked_time.comp (z.fst'.prod (A.prod u.fst')))
  let r := hf.comp (masked_time.comp (z.fst'.prod (B.prod u.snd')))
  let m := (listAppend citiesEnc).comp (l.prod r)
  exact (perm_time.comp (p.prod ab)).ite ((arrange_time k).comp (p.prod (ab.prod m))) (blanks_time.comp p)

theorem split_pack (hf : Matches d k f S) (hn : ∀ x, 0 ≤ π x)
    (hl : ps.length ≤ k) (g : Guess (Fin N)) :
    split k f (pack d π ps) (guess g) = out (splitTrial d S π ps g) := by
  obtain ⟨⟨qs,rs⟩,l,e⟩ := g
  let A := region d l.toFinset e
  have he : demands qs ++ demands rs = demands (qs ++ rs) := (List.map_append).symm
  unfold split
  simp only [guess,he,show (pack d π ps).2.2.2 = demands ps from rfl,perm_pack,splitTrial]
  by_cases hp : ps.Perm (qs ++ rs)
  · have hh := hp.length_eq
    rw [List.length_append] at hh
    rw [ite_eq_left hp,dite_eq_left hp,zone_pack,minus_pack,masked_pack,masked_pack,
      hf _ (restrict_nn hn A) qs (by omega),hf _ (restrict_nn hn Aᶜ) rs (by omega)]
    let a := S (restrictTo π A) qs
    let b := S (restrictTo π Aᶜ) rs
    have hh' : out a ++ out b = blocks (a.blocks ++ b.blocks) := List.map_append.symm
    rw [hh',arrange_pack hl hp (blocks_append a.tracks b.tracks)]
    rfl
  · rw [ite_eq_right hp,dite_eq_right hp,blanks_pack]

def basicRun (G : GraphAlgo) (k h : ℕ) : ℕ → MultiSolver
  | 0 => leaf G
  | i+1 => fun q => select q (leaf G q) ((choices k h q).map (split k (basicRun G k h i) q))

theorem basic_time (hg : TimedGraph G) (k h i : ℕ) : Timed (basicRun G k h i) := by
  induction i with
  | zero => exact leaf_time hg
  | succ i ih =>
    exact select_time.comp ((id'.prod (leaf_time hg)).prod
      (over (choices_time k h) (split_time k ih)))

theorem basic_pack (hd : Split.Metric d) (hg : Realizes G (packMatrix d) R) (k h i : ℕ) :
    Matches d k (basicRun G k h i) (basic (List.finRange N) d R h i) := by
  induction i with
  | zero => exact fun _ hn _ _ => leaf_pack hg hn
  | succ i ih =>
    intro π hn ps hl
    have hh : ((choices k h (pack d π ps)).map (split k (basicRun G k h i) (pack d π ps))) =
        ((guesses (List.finRange N) ps.length h).map
          (splitTrial d (basic (List.finRange N) d R h i) π ps)).map out :=
      over_eq (choices_pack hl) (fun g _ => split_pack ih hn hl g)
    simp only [basicRun,basic]
    rw [leaf_pack hg hn,hh,select_exact hd]

end PCTSP.RoutingReduction.Tape
