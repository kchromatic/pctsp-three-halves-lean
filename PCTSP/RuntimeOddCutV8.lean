module

public import Uniform.Frontier.TCutAnswer

@[expose] public section

/-! Concrete signed-integer box-and-odd-cut separation on the same
binary/unary encoded machine model as the WTAP parity-cut development.
The graph is static; edge labels are indices, so parallel edges survive. -/
namespace PCTSP.RuntimeOddCut
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow
open WTAP.Frontier.ParityCut

abbrev Point := ℤ × List ℤ
abbrev Input := (Net × Mask) × Point
abbrev Row := (Bool × Bool) × ℕ × Mask
abbrev pointEnc := encProd encIntBin (encList encIntBin)
abbrev inputEnc := encProd (encProd netEnc maskEnc) pointEnc
abbrev rowEnc := encProd (encProd encBool encBool) (encProd encUnary maskEnc)

/-- Lower/upper box violation first, on the finite list of labelled edges. -/
def boxBad (p : Input) (i : ℕ) : Bool :=
  decide (p.2.2.getD i 0 < 0) || decide (p.2.1 < p.2.2.getD i 0)

def screen (p : Input) : Option ℕ :=
  (List.range p.1.1.2.length).find? (boxBad p)

/-- Once the box checks pass, the naturals encode the exact nonnegative
integer capacities, with denominator kept separately. -/
def reweight (p : Input) : Net := (p.1.1.1,
  (List.range p.1.1.2.length).map fun i =>
    ((record p.1.1 i).1,(p.2.2.getD i 0).toNat))

def minimum (p : Input) : ℕ × Mask := answer (reweight p,p.1.2)

def finish (p : Input) : Option Row :=
  if count p.1.2 = 0 then none else
  let q := minimum p
  if (q.1 : ℤ) < p.2.1 then some ((true,false),0,q.2) else none

def boxRow (p : Input) (i : ℕ) : Row :=
  ((false, !(decide (p.2.2.getD i 0 < 0))),i,[])

def separate (p : Input) : Option Row :=
  let s := screen p
  if s.isSome then some (boxRow p (s.getD 0)) else finish p

/-- Every arithmetic field is signed binary except graph indices. -/
theorem boxBad_time : ComputableInPolyTime
    (fun p : Input × ℕ => boxBad p.1 p.2)
    (encProd inputEnc encUnary) encBool := by
  let i := fst inputEnc encUnary
  let j := snd inputEnc encUnary
  let x := listGetDWithInput i.snd'.snd' j (0 : ℤ)
  exact bool_or.comp ((intBin_lt' x (const 0)).prod (intBin_lt' i.snd'.fst' x))

theorem screen_time : ComputableInPolyTime screen inputEnc (encSilentOption encUnary) := by
  have p := (id' (encIn := inputEnc)).fst'
  exact findWithInput (test := boxBad) (range.comp ((length_list edgeEnc).comp p.fst'.snd'))
    boxBad_time

theorem reweight_time : ComputableInPolyTime reweight inputEnc netEnc := by
  let h := id' (encIn := inputEnc)
  let i := fst inputEnc encUnary
  let j := snd inputEnc encUnary
  have g := i.fst'.fst'
  have w := (intBin_toNat.comp (listGetDWithInput i.snd'.snd' j (0 : ℤ)))
  have t := ((record_time.comp (g.prod j))).fst'.prod w
  exact h.fst'.fst'.fst'.prod (listTabulate ((length_list edgeEnc).comp h.fst'.fst'.snd') t)

theorem minimum_time : ComputableInPolyTime minimum inputEnc (encProd encNat maskEnc) :=
  answer_time.comp (reweight_time.prod (id' (encIn := inputEnc)).fst'.snd')

theorem finish_time : ComputableInPolyTime finish inputEnc (encSilentOption rowEnc) := by
  have h := id' (encIn := inputEnc)
  have empty := (count_time.comp h.fst'.snd').decide_eq' (const 0)
  have a := minimum_time
  have lt := intBin_lt' (intBin_natCast.comp a.fst') h.snd'.fst'
  have out := (optionSome rowEnc).comp ((const (true,false)).prod ((const 0).prod a.snd'))
  apply (empty.ite (const none) (lt.ite out (const none))).of_enc_eq
  intro x
  simp [finish, Function.comp_apply]

theorem boxRow_time : ComputableInPolyTime
    (fun p : Input × ℕ => boxRow p.1 p.2) (encProd inputEnc encUnary) rowEnc := by
  let i := fst inputEnc encUnary
  let j := snd inputEnc encUnary
  have x := listGetDWithInput i.snd'.snd' j (0 : ℤ)
  exact ((const false).prod (bool_not.comp (intBin_lt' x (const 0)))).prod (j.prod (const []))

theorem separate_time : ComputableInPolyTime separate inputEnc (encSilentOption rowEnc) := by
  have yes := optionIsSome screen_time
  have j := optionGetDWithInput screen_time (const 0)
  have out := (optionSome rowEnc).comp (boxRow_time.comp ((id' (encIn := inputEnc)).prod j))
  exact yes.ite out finish_time

#print axioms separate_time
end PCTSP.RuntimeOddCut
