module

public import PCTSP.RoutingFirstV13
public import PCTSP.RoutingGenerateV13

@[expose] public section

/-! Indexed lists of compact route blocks and the elementary splice query. -/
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
abbrev K := List ℕ × Es
abbrev Row := K × Bs
abbrev Tab := List Row
abbrev keyEnc := encProd citiesEnc encEs
abbrev rowEnc := encProd keyEnc encB
abbrev tabEnc := encList rowEnc

def index (k : Key (Fin N)) : K := (flag k.1,demands k.2)
def row (x : Entry (Fin N)) : Row := (index x.1,out x.2)
def indices (w : ℕ) (q : Q) (s : ℕ) : List K :=
  (prefixList q s).product (words ((vertices q).product (vertices q)) w)

theorem index_inj : Function.Injective (@index N) := by
  intro a b h
  have he : flag a.1 = flag b.1 := congrArg Prod.fst h
  refine Prod.ext ?_ (List.map_injective_iff.mpr edge_inj (congrArg Prod.snd h))
  ext x
  rw [← mem_flag,← mem_flag x b.1,he]

theorem indices_pack :
    indices w (pack d π ps) s.val = (keys (List.finRange N) d s w).map index := by
  rw [indices,prefix_pack,pack_vertices,product_map,words_map,product_map]
  rfl

theorem indices_time (w : ℕ) :
    ComputableInPolyTime (fun z : Q × ℕ => indices w z.1 z.2)
      (encProd encQ encUnary) (encList keyEnc) := by
  let v := vertices_time.comp (fst encQ encUnary)
  exact cross prefix_time ((words_time encE w).comp (cross v v))

def fetch (xs : Tab) (k : K) :=
  (((xs.filter (fun t => decide (t.1 = k))).map Prod.snd).headD (blanks k.2))

theorem fetch_time : ComputableInPolyTime (fun z : Tab × K => fetch z.1 z.2)
    (encProd tabEnc keyEnc) encB := by
  let z := id' (encIn := encProd (encProd tabEnc keyEnc) rowEnc)
  let t := keep (fst tabEnc keyEnc) (decide_eq' z.snd'.fst' z.fst'.snd')
  exact listHeadDWithInput ((map (snd _ _)).comp t) (blanks_time.comp (snd _ _).snd')

theorem fetch_pack (xs : List (Entry (Fin N))) :
    fetch (xs.map row) (flag D,demands ps) = out (lookup D ps xs) := by
  induction xs with
  | nil => exact blanks_pack ps
  | cons a xs ih =>
    obtain ⟨r,b⟩ := a
    by_cases h : r = (D,ps)
    · subst r
      simp [lookup,fetch,row,index]
    · have h' : index r ≠ (flag D,demands ps) := fun he => h (index_inj he)
      rw [lookup,dite_eq_right h]
      simpa only [fetch,List.map_cons,List.filter_cons,row,h',decide_false,Bool.false_eq_true,
        ite_false] using ih

abbrev Context := Q × Tab × K × List ℕ
abbrev ctxEnc := encProd encQ (encProd tabEnc (encProd keyEnc citiesEnc))

def runPlan (w : ℕ) (f : MultiSolver) (q : Q) (prev : Tab) (r : K)
    (A : List ℕ) (c : PatternCode) : Bs :=
  let l := fetch prev (meet q r.1 A,c.1)
  let u := masked q r.1 r.2
  let b := f (masked u (minus q A) c.2.1)
  execute w (c.2.2,l,b)

theorem runPlan_time (w : ℕ) (hf : Timed f) : ComputableInPolyTime
    (fun z : Context × PatternCode =>
      runPlan w f z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2)
    (encProd ctxEnc codeEnc) encB := by
  let z := id' (encIn := encProd ctxEnc codeEnc)
  let q := z.fst'.fst'
  let r := z.fst'.snd'.snd'.fst'
  let a := z.fst'.snd'.snd'.snd'
  let c := z.snd'
  let m := meet_time.comp (q.prod (r.fst'.prod a))
  let l := fetch_time.comp (z.fst'.snd'.fst'.prod (m.prod c.fst'))
  let u := masked_time.comp (q.prod r)
  let v := minus_time.comp (q.prod a)
  let b := hf.comp (masked_time.comp (u.prod (v.prod c.snd'.fst')))
  exact (execute_time w).comp (c.snd'.snd'.prod (l.prod b))

theorem runPlan_pack (hf : Matches d w f S) (hn : ∀ x, 0 ≤ π x)
    (prev : List (Entry (Fin N))) {p : Plan qs} (hp : p ∈ plans (List.finRange N) w qs) :
    runPlan w f (pack d π ps) (prev.map row) (flag D,demands qs) (flag A) (encode p) =
      out (trial π S prev D A p) := by
  have hw := plan_width _ hp
  simp only [runPlan,encode,meet_pack,fetch_pack,masked_pack,minus_pack]
  rw [hf _ (restrict_nn (restrict_nn hn D) Aᶜ) _ (by omega)]
  exact execute_pack _ _ _ hw

end PCTSP.RoutingReduction.Tape
