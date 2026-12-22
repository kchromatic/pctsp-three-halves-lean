module

public import PCTSP.RoutingProgramV13

@[expose] public section

/-! Compile complete splice menus by bounded-depth expansion. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

def alternatives (e : E) (c : List ℕ) (p : PatternCode) :=
  let l := (e::p.1,p.2.1,(true,c)::p.2.2)
  let r := (p.1,e::p.2.1,(false,c)::p.2.2)
  if c.isEmpty then [l,r] else [l,l,r,r]

abbrev genEnc := encProd citiesEnc encEs
def generate : ℕ → List ℕ × Es → List PatternCode
  | 0,(_,ps) => if ps.isEmpty then [([],[],[])] else []
  | k+1,(vs,ps) =>
    if ps.isEmpty then [([],[],[])] else
    let e := ps.headD (0,0)
    (generate k (vs,ps.tail)).flatMap (alternatives e []) ++
      vs.flatMap fun x => vs.flatMap fun y =>
        (generate k (vs,(y,e.2)::ps.tail)).flatMap (alternatives (e.1,x) [x,y])

theorem alternatives_time :
    ComputableInPolyTime (fun z : (E × List ℕ) × PatternCode => alternatives z.1.1 z.1.2 z.2)
      (encProd (encProd encE citiesEnc) codeEnc) (encList codeEnc) := by
  let z := id' (encIn := encProd (encProd encE citiesEnc) codeEnc)
  let e := z.fst'.fst'
  let c := z.fst'.snd'
  let p := z.snd'
  let y (b : Bool) := push ((const (encOut := encBool) b).prod c) p.snd'.snd'
  let l := (push e p.fst').prod (p.snd'.fst'.prod (y true))
  let r := p.fst'.prod ((push e p.snd'.fst').prod (y false))
  exact ((listIsEmpty' _).comp c).ite (push l (push r (const [])))
    (push l (push l (push r (push r (const [])))))

theorem generate_time (w : ℕ) :
    ComputableInPolyTime (generate w) genEnc (encList codeEnc) := by
  let z := id' (encIn := genEnc)
  let t := (listIsEmpty' _).comp z.snd'
  induction w with
  | zero => exact t.ite (const [([],[],[])]) (const [])
  | succ k ih =>
    let e := listHeadDWithInput z.snd' (const (0,0))
    let tail := (listTail _).comp z.snd'
    let l := many (ih.comp (z.fst'.prod tail)) (alternatives_time.comp
      (((e.prod (const [])).comp (fst _ _)).prod (snd _ _)))
    let m := id' (encIn := encProd (encProd genEnc encUnary) encUnary)
    let a := m.fst'.fst'
    let x := m.fst'.snd'
    let y := m.snd'
    let r := ih.comp (a.fst'.prod (push (y.prod (e.snd'.comp a)) (tail.comp a)))
    let p := ((e.fst'.comp a).prod x).prod (push x (push y (const [])))
    let v := many r (alternatives_time.comp ((p.comp (fst _ _)).prod (snd _ _)))
    let o := many z.fst' (many (z.fst'.comp (fst _ _)) v)
    exact t.ite (const [([],[],[])]) ((listAppend _).comp (l.prod o))

theorem generate_pack (vs : List (Fin N)) :
    generate w (vs.map Fin.val,demands ps) = (plans vs w ps).map encode := by
  induction w generalizing ps with
  | zero =>
    cases ps <;> simp [generate,demands,plans,encode,zeroPlan,code]
  | succ k ih =>
    cases ps with
    | nil => simp [generate,demands,plans,encode,zeroPlan,code]
    | cons e ps =>
      obtain ⟨a,b⟩ := e
      rw [generate,plans]
      have h (y : Fin N) : (y.val,b.val)::demands ps = demands ((y,b)::ps) := rfl
      rw [show demands ((a,b)::ps) = (a.val,b.val)::demands ps from rfl]
      simp only [
        List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,List.tail_cons]
      simp only [
        List.map_append,List.map_flatMap,List.flatMap_map,h,ih]
      rfl

end PCTSP.RoutingReduction.Tape
