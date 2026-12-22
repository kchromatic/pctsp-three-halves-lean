module

public import PCTSP.RuntimePruneV8
public import PCTSP.RuntimeActiveDataV8
public import PCTSP.RuntimeRayV8

@[expose] public section

namespace PCTSP.RuntimeWalk
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeOddCut

def nativeStep (p : Params) (s : State) : Option Move :=
  RuntimeRay.shoot (p.1,(s.1,(RuntimeActiveData.orient p.2.1
    (RuntimeActiveData.tangent (p.1.1,s.2)),p.2.2)))

theorem nativeStep_time : ComputableInPolyTime (fun z : Params × State => nativeStep z.1 z.2)
    (encProd paramsEnc stateEnc) (encSilentOption moveEnc) := by
  let p := fst paramsEnc stateEnc
  let s := snd paramsEnc stateEnc
  have t := RuntimeActiveData.tangent_time.comp (p.fst'.fst'.prod s.snd')
  have v := RuntimeActiveData.orient_time.comp (p.snd'.fst'.prod t)
  exact RuntimeRay.shoot_time.comp (p.fst'.prod (s.fst'.prod (v.prod p.snd'.snd')))

def pointBits (m f : ℕ) := 2*(f+2)+1+m*(2*(f+2)+1)
def budget (p : Params) :=
  2*pointBits p.1.1.2.length p.2.2.2+1 + (2*(2*p.1.1.2.length+3*p.1.1.1+20)+20)

theorem budget_time : ComputableInPolyTime budget paramsEnc encUnary := by
  let p := id' (encIn := paramsEnc)
  have m := (length_list edgeEnc).comp p.fst'.fst'.snd'
  have n := p.fst'.fst'.fst'
  have f := p.snd'.snd'.snd'
  have c := unary_add' (unary_mul' (const 2) (unary_add' f (const 2))) (const 1)
  have pb := unary_add' c (unary_mul' m c)
  have rb := unary_add' (unary_add' (unary_mul' (const 2) m)
    (unary_mul' (const 3) n)) (const 20)
  exact unary_add' (unary_add' (unary_mul' (const 2) pb) (const 1))
    (unary_add' (unary_mul' (const 2) rb) (const 20))

abbrev NativeInput := Params × Point
abbrev nativeInputEnc := encProd paramsEnc pointEnc

def nativeWalk (p : NativeInput) : State :=
  walk nativeStep ((p.1,budget p.1),p.2)

theorem nativeWalk_time : ComputableInPolyTime nativeWalk nativeInputEnc stateEnc := by
  let p := fst paramsEnc pointEnc
  exact (walk_time nativeStep_time).comp ((p.prod (budget_time.comp p)).prod (snd paramsEnc pointEnc))

def support (p : Point) : Mask := p.2.map fun b => decide (0 < b)

theorem support_time : ComputableInPolyTime support pointEnc maskEnc :=
  (map (intBin_lt' (const 0) id')).comp (snd encIntBin (encList encIntBin))

/-- The actual active walk and deletion pass, with common-scale integer
costs, homogeneous feasible start, binary M, and unary bisection fuel.
A guard makes the machine total and uniformly polynomial on arbitrary
inputs. Its inactivity on valid inputs is a separate semantic theorem. -/
def nativeJoin (p : NativeInput) : Mask :=
  RuntimePrune.prune (p.1.1,support (nativeWalk p).1)

theorem nativeJoin_time : ComputableInPolyTime nativeJoin nativeInputEnc maskEnc :=
  RuntimePrune.prune_time.comp ((fst paramsEnc pointEnc).fst'.prod (support_time.comp nativeWalk_time.fst'))

#print axioms nativeJoin_time
end PCTSP.RuntimeWalk
