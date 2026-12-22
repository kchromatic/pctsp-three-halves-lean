module

public import PCTSP.RoutingListsV13

@[expose] public section

/-! A splice program consumes one left or right block per instruction. Its
payload is either empty or the two ends of the next crossing edge. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

abbrev Cmd := Bool × List ℕ
abbrev Prog := List Cmd
abbrev PatternCode := Es × Es × Prog
abbrev cmdEnc := encProd encBool citiesEnc
abbrev progEnc := encList cmdEnc
abbrev codeEnc := encProd encEs (encProd encEs progEnc)
abbrev runEnc := encProd progEnc (encProd encB encB)
variable {j : Fin N × Fin N → ℕ}

def code {ps qs rs : List (Fin N × Fin N)} {j : Fin N × Fin N → ℕ}
    (z : Weave ps qs rs j) : Prog :=
  match z with
  | .nil => []
  | .left z => (true,[]) :: code z
  | .right z => (false,[]) :: code z
  | @Weave.linkL _ _ _ _ _ _ _ x y _ _ _ z => (true,[x.val,y.val]) :: code z
  | @Weave.linkR _ _ _ _ _ _ _ x y _ _ _ z => (false,[x.val,y.val]) :: code z

def encode (p : Plan ps) : PatternCode := (demands p.l,demands p.r,code p.ok)

def joinBlock (c mid : List ℕ) (bs : Bs) :=
  if c.isEmpty then mid::bs else (mid ++ (c ++ bs.headD []))::bs.tail

def execute : ℕ → Prog × Bs × Bs → Bs
  | 0,_ => []
  | w+1,(p,l,r) =>
    let c := p.headD (true,[])
    if p.isEmpty then [] else
    joinBlock c.2 ((if c.1 then l else r).headD [])
      (execute w (p.tail,if c.1 then (l.tail,r) else (l,r.tail)))

theorem join_time : ComputableInPolyTime (fun z : List ℕ × List ℕ × Bs => joinBlock z.1 z.2.1 z.2.2)
    (encProd citiesEnc (encProd citiesEnc encB)) encB := by
  let z := id' (encIn := encProd citiesEnc (encProd citiesEnc encB))
  let v := (listAppend encUnary).comp (z.fst'.prod (listHeadDWithInput z.snd'.snd' (const [])))
  exact ((listIsEmpty' _).comp z.fst').ite (push z.snd'.fst' z.snd'.snd')
    (push ((listAppend encUnary).comp (z.snd'.fst'.prod v)) ((listTail _).comp z.snd'.snd'))

theorem execute_time (w : ℕ) : ComputableInPolyTime (execute w) runEnc encB := by
  induction w with
  | zero => exact const []
  | succ w ih =>
    let z := id' (encIn := runEnc)
    let c := listHeadDWithInput z.fst' (const (true,[]))
    let l := z.snd'.fst'
    let r := z.snd'.snd'
    let x := listHeadDWithInput (c.fst'.ite l r) (const [])
    let t := c.fst'.ite (((listTail _).comp l).prod r) (l.prod ((listTail _).comp r))
    let out := ih.comp (((listTail _).comp z.fst').prod t)
    exact ((listIsEmpty' _).comp z.fst').ite (const []) (join_time.comp (c.snd'.prod (x.prod out)))

theorem blocks_head (xs : Blocks (Fin N)) : (blocks xs).headD [] = (xs.headD []).map Fin.val := by
  cases xs <;> rfl

theorem blocks_tail (xs : Blocks (Fin N)) : (blocks xs).tail = blocks xs.tail := by
  cases xs <;> rfl

theorem execute_pack (z : Weave ps qs rs j) (l r : Blocks (Fin N))
    (hw : qs.length + rs.length ≤ w) :
    execute w (code z,blocks l,blocks r) = blocks (z.run l r) := by
  induction z generalizing l r w with
  | nil => cases w <;> rfl
  | left _ ih | right _ ih | linkL _ _ ih | linkR _ _ ih =>
    cases w with
    | zero => simp at hw
    | succ w =>
      simp only [List.length_cons] at hw
      have hh := fun l r => ih l r (w := w) (by omega)
      simp only [code,execute,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,ite_true,
        List.tail_cons,blocks_head,blocks_tail,hh,Weave.run]
      simp only [joinBlock,List.isEmpty_nil,List.isEmpty_cons,ite_true,Bool.false_eq_true,
        ite_false,blocks_head,blocks_tail,stitch]
      simp only [blocks,List.map_cons,List.map_append,List.cons_append,List.nil_append]

theorem plan_width (cities : List (Fin N)) {p : Plan ps}
    (hp : p ∈ plans cities w ps) : p.l.length + p.r.length ≤ w := by
  induction w generalizing ps with
  | zero =>
    cases ps <;> simp [plans] at hp
    subst p; simp [zeroPlan]
  | succ w ih =>
    cases ps with
    | nil =>
      simp [plans] at hp
      subst p; simp [zeroPlan]
    | cons e ps =>
      obtain ⟨a,b⟩ := e
      rw [plans] at hp
      rcases List.mem_append.mp hp with h|h
      · obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
        have := ih hq
        simp [whole] at h
        rcases h with rfl|rfl <;> simp only [List.length_cons] <;> omega
      obtain ⟨x,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨y,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
      have := ih hq
      simp [links] at h
      rcases h with rfl|rfl|rfl|rfl <;> simp only [List.length_cons] <;> omega

end PCTSP.RoutingReduction.Tape
