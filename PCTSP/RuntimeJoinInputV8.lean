module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import PCTSP.RuntimeWalkNativeV8
public import PCTSP.RuntimeKernelBridgeV8
public import PCTSP.ActiveJoinInputV8

@[expose] public section

namespace PCTSP.RuntimeJoinInput
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeWalk RuntimeOddCut

abbrev Input := Static × (List ℚ × List ℚ)
abbrev inputEnc := encProd staticEnc (encProd (encList encRat) (encList encRat))
abbrev KBound := WTAP.Frontier.Active.KernelBound

def clipped (z : List ℚ) : List ℚ := z.map fun q => min q 1

theorem clipped_time : ComputableInPolyTime clipped (encList encRat) (encList encRat) := by
  have one := const (encIn := encRat) (encOut := encRat) 1
  have h := (rat_lt' id' one).ite id' one
  exact map (h.of_enc_eq fun q => by
    rcases lt_or_ge q 1 with hq|hq
    · simp [hq,min_eq_left hq.le]
    · simp [not_lt.mpr hq,min_eq_right hq])

def start (z : List ℚ) : Point :=
  let p := clipped z
  (WTAP.Frontier.scale p,RuntimeActiveData.clearCosts p)

theorem scale_time : ComputableInPolyTime WTAP.Frontier.scale (encList encRat) encNat :=
  binary_prod.comp (.map rat_den)

theorem start_time : ComputableInPolyTime start (encList encRat) pointEnc :=
  ((intBin_natCast.comp scale_time).prod RuntimeActiveData.clearCosts_time).comp clipped_time

theorem width_time (K : KBound) : ComputableInPolyTime (RuntimeKernel.width K) encUnary encUnary := by
  let m := id' (encIn := encUnary)
  have a := unary_add' (unary_mul' (const 2) m) (const 1)
  have b := unary_mul' m (const 17)
  have c := unary_add' (unary_mul' (const 2) b) (const 1)
  have mat := unary_add' a (unary_add' a (unary_mul' m c))
  apply (unary_mul' (const K.c) ((unary_pow K.d).comp (unary_add' mat (const 1)))).of_enc_eq
  intro x
  simp [RuntimeKernel.width,RuntimeKernel.matrixBits,WTAP.Frontier.Active.width,Function.comp_apply]

theorem lossWidth_time (K : KBound) : ComputableInPolyTime (RuntimeKernel.lossWidth K) encUnary encUnary :=
  unary_add' (width_time K) id'

theorem lossBound_time (K : KBound) : ComputableInPolyTime (RuntimeKernel.lossBound K) encUnary encNat := by
  have m := id' (encIn := encUnary)
  have mx := (unary_le.comp (m.prod (const 1))).ite (const 1) m
  apply (binary_mul' (unary_to_binary.comp mx) (binary_pow' (const 2) (width_time K))).of_enc_eq
  intro x
  simp only [RuntimeKernel.lossBound,Function.comp_apply,decide_eq_true_eq]
  split
  · rw [max_eq_left (by omega)]
  · rw [max_eq_right (by omega)]

/-- Select unary fuel from the actual clipped rational input width.
All quantities are computed from the tape; M itself is binary. -/
def params (K : KBound) (p : Input) : Params :=
  let m := p.1.1.2.length
  (p.1,(RuntimeActiveData.clearCosts p.2.1,
     (RuntimeKernel.lossBound K m,ActiveJoin.fuel m (WTAP.Frontier.bits (clipped p.2.2))
       (RuntimeKernel.lossWidth K m))))

theorem bits_time : ComputableInPolyTime WTAP.Frontier.bits (encList encRat) encUnary := by
  have raw : ComputableInPolyTime (fun z => encList encRat z) (encList encRat) encBits := .of_eq fun _ => rfl
  exact (length encBool).comp raw

theorem params_time (K : KBound) : ComputableInPolyTime (params K) inputEnc paramsEnc := by
  let p := id' (encIn := inputEnc)
  have m := (length_list edgeEnc).comp p.fst'.fst'.snd'
  have b := bits_time.comp (clipped_time.comp p.snd'.snd')
  have w := (lossWidth_time K).comp m
  have f := unary_add' (unary_add' b (unary_mul' (unary_add' m (const 2)) w)) (const 1)
  exact p.fst'.prod ((RuntimeActiveData.clearCosts_time.comp p.snd'.fst').prod
    (((lossBound_time K).comp m).prod f))

def join (K : KBound) (p : Input) : Mask :=
  nativeJoin (params K p,start p.2.2)

theorem join_time (K : KBound) : ComputableInPolyTime (join K) inputEnc maskEnc :=
  nativeJoin_time.comp ((params_time K).prod (start_time.comp (snd staticEnc (encProd (encList encRat) (encList encRat))).snd'))

#print axioms join_time
end PCTSP.RuntimeJoinInput
