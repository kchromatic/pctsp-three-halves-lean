module

public import Uniform.Frontier.TCutActionTime

@[expose] public section

/-!
Each instruction replaces the top frame by at most two frames. All
new masks have at most n entries, even if an arbitrary input stack
contains invalid frames. This gives additive growth at every step.
-/
namespace WTAP.Frontier.ParityCut
open Turing.MultiTapeTM ComputableInPolyTime Flow

private theorem mask_len (X : Mask) : (maskEnc X).length = 3 * X.length := by
  induction X with
  | nil => rfl
  | cons b X ih =>
    rw [maskEnc,length_encList,List.map_cons,List.sum_cons,← length_encList]
    change 2 * [b].length + 1 + (maskEnc X).length = _
    rw [ih,List.length_cons]
    simp
    omega

private theorem stack_cons (f : Frame) (fs : List Frame) :
    (stackEnc (f :: fs)).length = 2 * (frameEnc f).length + 1 + (stackEnc fs).length := by
  simp only [stackEnc,length_encList,List.map_cons,List.sum_cons]

private theorem action_bound (g : Net) (f : Frame) (X : Mask) :
    (stateEnc (action g f X)).length ≤ 100 * g.1 + 100 := by
  have hn : (stackEnc []).length = 0 := rfl
  unfold action
  dsimp only
  repeat' split
  all_goals try unfold pick
  all_goals try unfold improve
  all_goals try split
  all_goals
    simp only [stateEnc,length_encProd,stack_cons,encBool_apply,List.length_cons,mask_len,hn,call,merge,finish,fork,
      fit,project,inside,pair,remove,erase,List.length_map,List.length_range,List.length_nil]
    omega

private theorem stack_append (xs ys : List Frame) :
    (stackEnc (xs ++ ys)).length = (stackEnc xs).length + (stackEnc ys).length := by
  simp only [stackEnc,length_encList,List.map_append,List.sum_append]

theorem tick_growth (g : Net) (z : State) :
    (stateEnc (tick g z)).length ≤ (stateEnc z).length + (100*g.1+100) := by
  rcases z with ⟨_|⟨f,fs⟩,x⟩
  · exact Nat.le_add_right _ _
  · change (stateEnc ((action g f x).1 ++ fs,(action g f x).2)).length ≤ _
    have h := action_bound g f x
    simp only [stateEnc,length_encProd,stack_append,stack_cons] at h ⊢
    omega

theorem minimum_time : ComputableInPolyTime minimum inputEnc maskEnc := by
  have g := fst netEnc maskEnc
  have T := snd netEnc maskEnc
  have init : ComputableInPolyTime (fun z : Net × Mask => ([call z.2],([] : Mask)))
      inputEnc stateEnc :=
    ((cons frameEnc).comp (((const (false,false)).prod (T.prod (const []))).prod
      (const []))).prod (const [])
  have steps := unary_succ.comp (unary_mul' (const 4) g.fst')
  exact (iterateWith_of_bounded_growth (step := tick) g steps init tick_time
    (((PolyBounded.const 100).mul g.fst'.polyBounded).add (.const 100))
    (fun z => tick_growth z.1)).snd'

#print axioms minimum_time
end WTAP.Frontier.ParityCut
