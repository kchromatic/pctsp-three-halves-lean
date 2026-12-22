module

public import PCTSP.RuntimeWalkV8

@[expose] public section

namespace PCTSP.RuntimePrune
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeOddCut RuntimeWalk

def erase (s : Mask) (i : ℕ) : Mask :=
  (List.range s.length).map fun j => s.getD j false && decide (j ≠ i)

theorem erase_length (s : Mask) (i : ℕ) : (erase s i).length = s.length := by simp [erase]

def point (s : Mask) : Point := (1, s.map fun b => if b then 1 else 0)

def step (p : Static) (s : Mask) (i : ℕ) : Mask :=
  let t := erase s i
  if (separate (p,point t)).isNone then t else s

def prune (p : Static × Mask) : Mask :=
  (List.range p.1.1.2.length).foldl (step p.1) p.2

theorem erase_time :
    ComputableInPolyTime (fun z : Mask × ℕ => erase z.1 z.2)
      (encProd maskEnc encUnary) maskEnc := by
  let p := fst maskEnc encUnary
  let x := fst (encProd maskEnc encUnary) encUnary
  let j := snd (encProd maskEnc encUnary) encUnary
  have b := listGetDWithInput x.fst' j false
  have ne := bool_not.comp (j.decide_eq' x.snd')
  exact listTabulate ((length_list encBool).comp p) (bool_and.comp (b.prod ne))

theorem point_time : ComputableInPolyTime point maskEnc pointEnc := by
  have bit : ComputableInPolyTime (fun b : Bool => if b then (1:ℤ) else 0) encBool encIntBin :=
    (id' (encIn := encBool)).ite (const 1) (const 0)
  exact (const 1).prod (map bit)

theorem step_time : ComputableInPolyTime
    (fun z : (Static × Mask) × ℕ => step z.1.1 z.1.2 z.2)
    (encProd (encProd staticEnc maskEnc) encUnary) maskEnc := by
  let p := (fst (encProd staticEnc maskEnc) encUnary)
  let i := snd (encProd staticEnc maskEnc) encUnary
  have t := erase_time.comp (p.snd'.prod i)
  have q := separate_time.comp (p.fst'.prod (point_time.comp t))
  apply ((bool_not.comp (optionIsSome q)).ite t p.snd').of_enc_eq
  intro z
  cases h : separate (z.1.1,point (erase z.1.2 z.2)) <;> simp [step, Function.comp_apply,h]

theorem mask_length_enc (s : Mask) : (maskEnc s).length = 3*s.length := by
  simp [maskEnc,length_encList,Nat.mul_comm]

theorem step_length (p : Static) (s : Mask) (i : ℕ) :
    (step p s i).length = s.length := by
  dsimp only [step]
  split <;> simp [erase_length]

theorem prune_time : ComputableInPolyTime prune (encProd staticEnc maskEnc) maskEnc := by
  let p := fst staticEnc maskEnc
  let s := snd staticEnc maskEnc
  have xs := range.comp ((length_list edgeEnc).comp p.fst'.snd')
  exact foldlWith_of_bounded_growth (step := step) p xs s step_time (const 0 (encIn := encProd staticEnc maskEnc)).polyBounded
    (by intro z state i _; simp only [mask_length_enc,step_length,Nat.add_zero,le_refl])

#print axioms prune_time
end PCTSP.RuntimePrune
