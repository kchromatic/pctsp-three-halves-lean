module

public import PCTSP.RuntimeOddCutV8
public import PCTSP.RuntimeKernelV8

@[expose] public section

namespace PCTSP.RuntimeWalk
set_option maxHeartbeats 800000
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow
open RuntimeOddCut WTAP.Frontier.ParityCut

abbrev Static := Net × Mask
abbrev staticEnc := encProd netEnc maskEnc
abbrev Params := Static × (List ℤ × (ℕ × ℕ))
abbrev paramsEnc := encProd staticEnc (encProd (encList encIntBin) (encProd encNat encUnary))
abbrev State := Point × List Row
abbrev stateEnc := encProd pointEnc (encList rowEnc)
abbrev Move := Point × Row
abbrev moveEnc := encProd pointEnc rowEnc
abbrev WalkInput := (Params × ℕ) × Point
abbrev walkInputEnc := encProd (encProd paramsEnc encUnary) pointEnc
abbrev Step := Params → State → Option Move

/-- A guard gives a uniform machine bound even for malformed inputs.
The guard is inactive when every candidate has the certified width. -/
def push (b : ℕ) (u : Move) (s : State) : State :=
  if (moveEnc u).length ≤ b then (u.1,u.2::s.2) else s

theorem push_spec (b : ℕ) (u : Move) (s : State) (h : (moveEnc u).length ≤ b) :
    push b u s = (u.1,u.2::s.2) := by
  unfold push
  split
  · rfl
  · contradiction

theorem push_bound (b : ℕ) (u : Move) (s : State) :
    (stateEnc (push b u s)).length ≤ (stateEnc s).length + (2*b+1) := by
  unfold push
  split
  next h =>
    simp only [stateEnc,moveEnc,length_encProd,length_encList,List.map_cons,List.sum_cons] at h ⊢
    omega
  · omega

theorem push_time {γ : Type} {src : γ ↪ List Bool} {b : γ → ℕ} {u : γ → Move}
    {s : γ → State} (hb : ComputableInPolyTime b src encUnary)
    (hu : ComputableInPolyTime u src moveEnc) (hs : ComputableInPolyTime s src stateEnc) :
    ComputableInPolyTime (fun z => push (b z) (u z) (s z)) src stateEnc := by
  have raw : ComputableInPolyTime (fun w => moveEnc w) moveEnc encBits := .of_eq fun _ => rfl
  have ok := unary_le.comp (((length encBool).comp (raw.comp hu)).prod hb)
  apply (ok.ite (hu.fst'.prod ((cons rowEnc).comp (hu.snd'.prod hs.snd'))) hs).of_enc_eq
  intro z
  simp only [Function.comp_apply,push,decide_eq_true_eq]

def advance (step : Step) (p : Params × ℕ) (s : State) : State :=
  match step p.1 s with
  | none => s
  | some u => push p.2 u s

theorem advance_bound (step : Step) (p : Params × ℕ) (s : State) :
    (stateEnc (advance step p s)).length ≤ (stateEnc s).length + (2*p.2+1) := by
  unfold advance
  split
  · omega
  · exact push_bound _ _ _

theorem advance_time {step : Step}
    (ht : ComputableInPolyTime (fun z : Params × State => step z.1 z.2)
      (encProd paramsEnc stateEnc) (encSilentOption moveEnc)) :
    ComputableInPolyTime (fun z : (Params × ℕ) × State => advance step z.1 z.2)
      (encProd (encProd paramsEnc encUnary) stateEnc) stateEnc := by
  have p := fst (encProd paramsEnc encUnary) stateEnc
  have s := snd (encProd paramsEnc encUnary) stateEnc
  have u := ht.comp (p.fst'.prod s)
  have get := optionGetDWithInput u (const ((0,[]),((false,false),0,[])))
  apply ((optionIsSome u).ite (push_time p.snd' get s) s).of_enc_eq
  intro z
  cases h : step z.1.1 z.2 <;> simp [advance,Function.comp_apply,h]

def walk (step : Step) (x : WalkInput) : State :=
  ((advance step x.1)^[x.1.1.1.1.2.length] (x.2,[]))

theorem walk_time {step : Step}
    (ht : ComputableInPolyTime (fun z : Params × State => step z.1 z.2)
      (encProd paramsEnc stateEnc) (encSilentOption moveEnc)) :
    ComputableInPolyTime (walk step) walkInputEnc stateEnc := by
  have p := fst (encProd paramsEnc encUnary) pointEnc
  have s := snd (encProd paramsEnc encUnary) pointEnc
  have n := (length_list edgeEnc).comp p.fst'.fst'.fst'.snd'
  have g := unary_add' (unary_mul' (const 2) p.snd') (const 1)
  exact iterateWith_of_bounded_growth (step := advance step) p n
    (s.prod (const [])) (advance_time ht) g.polyBounded
    (fun z t => advance_bound step z.1 t)

#print axioms walk_time
end PCTSP.RuntimeWalk
