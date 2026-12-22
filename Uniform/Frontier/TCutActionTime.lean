module

public import Uniform.Frontier.TCutProgram

@[expose] public section

/-!
Cost of one minimum T-cut instruction. The input graph remains a
read-only parameter. Pending calls store just bit masks.
-/
namespace WTAP.Frontier.ParityCut
open Turing.MultiTapeTM ComputableInPolyTime Flow

variable {γ : Type} {src : γ ↪ List Bool} {g : γ → Net} {n i : γ → ℕ} {T A X : γ → Mask}
    (hg : ComputableInPolyTime g src netEnc) (hn : ComputableInPolyTime n src encUnary)
    (hT : ComputableInPolyTime T src maskEnc) (hA : ComputableInPolyTime A src maskEnc)
    (hi : ComputableInPolyTime i src encUnary) (hX : ComputableInPolyTime X src maskEnc)

include hn hT in
theorem fit_time : ComputableInPolyTime (fun z => fit (n z) (T z)) src maskEnc :=
  listTabulate (g := fun z i => (T z).getD i false) hn
    (listGetDWithInput (hT.comp (fst _ _)) (snd _ _) false)

include hn hT hA in
theorem inside_time : ComputableInPolyTime (fun z => inside (n z) (T z) (A z)) src maskEnc := by
  have p := fst src encUnary
  have j := snd src encUnary
  exact listTabulate (g := fun z i => (T z).getD i false && (A z).getD i false) hn
    (bool_and.comp ((listGetDWithInput (hT.comp p) j false).prod
      (listGetDWithInput (hA.comp p) j false)))

include hn hT hi in
theorem erase_time :
    ComputableInPolyTime (fun z => erase (n z) (T z) (i z)) src maskEnc := by
  have p := fst src encUnary
  have j := snd src encUnary
  exact listTabulate (g := fun z k => !(decide (k = i z)) && (T z).getD k false) hn
    (bool_and.comp ((bool_not.comp (j.decide_eq' (hi.comp p))).prod
      (listGetDWithInput (hT.comp p) j false)))

theorem opposite_time : ComputableInPolyTime opposite maskEnc maskEnc :=
  ComputableInPolyTime.map bool_not

include hn hA hi hX in
theorem project_time :
    ComputableInPolyTime (fun z => project (n z) (A z) (i z) (X z)) src maskEnc :=
  inside_time hn hA ((listGetDWithInput hX hi false).ite (opposite_time.comp hX) hX)

theorem terminals_time : ComputableInPolyTime terminals maskEnc (encList encUnary) :=
  filterWithInput (test := fun (t : Mask) i => t.getD i false)
    (range.comp (length_list encBool)) (listGetDWithInput (fst _ _) (snd _ _) false)

theorem count_time : ComputableInPolyTime count maskEnc encUnary :=
  (length_list encUnary).comp terminals_time

theorem first_time : ComputableInPolyTime first maskEnc encUnary :=
  listGetDWithInput terminals_time (const 0) 0

theorem second_time : ComputableInPolyTime second maskEnc encUnary :=
  listGetDWithInput terminals_time (const 1) 0

include hg hX in
theorem capacity_time : ComputableInPolyTime (fun z => capacity (g z) (X z)) src encNat := by
  have x := hX.comp (fst src edgeEnc)
  have a := snd src edgeEnc
  have h := (listGetDWithInput x a.fst'.fst' false).decide_eq'
    (listGetDWithInput x a.fst'.snd' false)
  apply (binary_sum.comp (mapWithInput (f := fun z (e : Edge) =>
    if decide ((X z).getD e.1.1 false = (X z).getD e.1.2 false) then 0 else e.2)
    hg.snd' (h.ite (const 0) a.snd'))).of_enc_eq
  intro z
  simp only [capacity,Function.comp_apply,decide_eq_true_eq]

include hg hT in
theorem pair_time : ComputableInPolyTime (fun z => pair (g z) (T z)) src maskEnc :=
  fit_time hg.fst' (cut_time.comp (hg.prod ((first_time.comp hT).prod (second_time.comp hT))))

include hn hT in
theorem remove_time : ComputableInPolyTime (fun z => remove (n z) (T z)) src maskEnc :=
  erase_time hn (erase_time hn hT (first_time.comp hT)) (second_time.comp hT)

include hg hA hX in
theorem pick_time : ComputableInPolyTime (fun z => pick (g z) (A z) (X z)) src maskEnc :=
  (binary_le' (capacity_time hg hA) (capacity_time hg hX)).ite hA hX

include hg hT hA hX in
theorem improve_time :
    ComputableInPolyTime (fun z => improve (g z) (A z) (T z) (X z)) src maskEnc := by
  have h := unary_lt.comp ((const 0).prod (count_time.comp hT))
  exact (bool_and.comp (h.prod (binary_lt' (capacity_time hg hX) (capacity_time hg hA)))).ite hX hA

include hT hX in
private theorem frame_time (tag : Bool × Bool) :
    ComputableInPolyTime (fun z => (tag,T z,X z)) src frameEnc :=
  (const tag).prod (hT.prod hX)

private theorem push_time {p q : γ → Frame} (hp : ComputableInPolyTime p src frameEnc)
    (hq : ComputableInPolyTime q src frameEnc) :
    ComputableInPolyTime (fun z => ([p z,q z],([] : Mask))) src stateEnc :=
  ((cons frameEnc).comp (hp.prod ((cons frameEnc).comp (hq.prod (const []))))).prod (const [])

abbrev actionEnc := encProd netEnc (encProd frameEnc maskEnc)

theorem action_time : ComputableInPolyTime
    (fun z : Net × Frame × Mask => action z.1 z.2.1 z.2.2) actionEnc stateEnc := by
  have g := fst netEnc (encProd frameEnc maskEnc)
  have f := (snd netEnc (encProd frameEnc maskEnc)).fst'
  have y := (snd netEnc (encProd frameEnc maskEnc)).snd'
  have t := fit_time g.fst' f.snd'.fst'
  have a := pair_time g t
  have d := remove_time g.fst' t
  have l := inside_time g.fst' t a
  have r := inside_time g.fst' t (opposite_time.comp a)
  have x := fit_time g.fst' y
  have cmp := pick_time g
    (project_time g.fst' a (second_time.comp t) f.snd'.snd')
    (project_time g.fst' (opposite_time.comp a) (first_time.comp t) y)
  have cmp' := improve_time g d a x
  have zero := (count_time.comp t).decide_eq' (const 0)
  have odd := binary_testBit (unary_to_binary.comp (count_time.comp l)) (const 0)
  have ask := odd.ite
    (push_time (frame_time d (const []) (false,false)) (frame_time t (const []) (false,true)))
    (push_time (frame_time l (const []) (false,false)) (frame_time t (const []) (true,false)))
  have save := push_time (frame_time r (const []) (false,false)) (frame_time t x (true,true))
  exact f.fst'.fst'.ite (f.fst'.snd'.ite ((const []).prod cmp) save)
    (f.fst'.snd'.ite ((const []).prod cmp')
      (zero.ite ((const []).prod (fit_time g.fst' (const []))) ask))

theorem tick_time : ComputableInPolyTime (fun p : Net × State => tick p.1 p.2)
    (encProd netEnc stateEnc) stateEnc := by
  have s := snd netEnc stateEnc
  have h := ((length_list frameEnc).comp s.fst').decide_eq' (const 0)
  have f := listGetDWithInput s.fst' (const 0) (call [])
  have a := action_time.comp ((fst _ _).prod (f.prod s.snd'))
  have rest := listDropWithInput s.fst' (const 1)
  exact h.ite s (((listAppend frameEnc).comp (a.fst'.prod rest)).prod a.snd')

#print axioms tick_time
end WTAP.Frontier.ParityCut
