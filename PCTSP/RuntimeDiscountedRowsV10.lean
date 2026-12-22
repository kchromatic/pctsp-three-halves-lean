module

public import PCTSP.RuntimeDiscountedSeparatorSpecV10

@[expose] public section

/-! Explicit rational coefficient vectors from the row identifiers of the
native discounted epigraph separator. Every row is represented by
two signed rational vectors and an upper bound. -/
namespace PCTSP.RuntimeDiscountedSeparator
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model RuntimeGraphOps
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

abbrev LinearRow := Primal × ℚ
abbrev linearRowEnc := encProd primalEnc encRat

def unitVec (n i : ℕ) (q : ℚ) : List ℚ :=
  (List.range n).map fun j => if j = i then q else 0

def maskVec (a : Mask) (q : ℚ) : List ℚ := a.map fun b => if b then q else 0

def boxOddRow (p : Input) (r : RuntimeOddCut.Row) : LinearRow :=
  let m := (graph p).2.length
  let u := (regions p).length
  let a := if r.1.1 then maskVec (cutMask (graph p) r.2.2) (-1)
      else unitVec m r.2.1 (if r.1.2 then 1 else -1)
  let c := if r.1.1 then -1 else if r.1.2 then 1 else 0
  ((a,List.replicate u 0),c)

def explicitRow (p : Input) (r : ℕ × ℕ) : LinearRow :=
  let m := (graph p).2.length
  let u := (regions p).length
  let i := r.2
  if r.1 = 1 then ((List.replicate m 0,unitVec u i (-1)),0)
  else if r.1 = 2 then ((List.replicate m 0,unitVec u i 1),m)
  else if r.1 = 3 then ((maskVec (cutMask (graph p) ((regions p).getD i [])) 1,unitVec u i (-1)),2)
  else ((lengths p,tolls p),threshold p)

def linearRow (p : Input) : Row → LinearRow := Sum.elim (boxOddRow p) (explicitRow p)
def separateLinear (p : Input) : Option LinearRow := (separate p).map (linearRow p)

def accepts (r : LinearRow) (z : Primal) : Prop :=
  ratDot r.1.1 z.1 + ratDot r.1.2 z.2 ≤ r.2

section Time

theorem unitVec_time : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℚ => unitVec x.1.1 x.1.2 x.2)
    (encProd (encProd encUnary encUnary) encRat) ratListEnc := by
  let e := encProd (encProd encUnary encUnary) encRat
  let a := fst e encUnary
  let j := snd e encUnary
  exact listTabulate (id' (encIn := e)).fst'.fst' (((j.decide_eq' a.fst'.snd').ite a.snd' (const 0)).of_enc_eq (fun _ => by simp))

theorem maskVec_time : ComputableInPolyTime (fun x : Mask × ℚ => maskVec x.1 x.2)
    (encProd maskEnc encRat) ratListEnc := by
  let p := fst (encProd maskEnc encRat) encBool
  let b := snd (encProd maskEnc encRat) encBool
  exact mapWithInput (fst _ _) (b.ite p.snd' (const 0))

theorem boxOddRow_time : ComputableInPolyTime (fun x : Input × RuntimeOddCut.Row => boxOddRow x.1 x.2)
    (encProd inputEnc RuntimeOddCut.rowEnc) linearRowEnc := by
  let p := fst inputEnc RuntimeOddCut.rowEnc
  let r := snd inputEnc RuntimeOddCut.rowEnc
  have g := graph_time.comp p
  have m := (length_list edgeEnc).comp g.snd'
  have u := (length_list maskEnc).comp (regions_time.comp p)
  have cut := cutMask_time.comp (g.prod r.snd'.snd')
  have a := r.fst'.fst'.ite (maskVec_time.comp (cut.prod (const (-1:ℚ))))
      (unitVec_time.comp ((m.prod r.snd'.fst').prod (r.fst'.snd'.ite (const 1) (const (-1:ℚ)))))
  have c := r.fst'.fst'.ite (const (encOut := encRat) (-1:ℚ)) (r.fst'.snd'.ite (const 1) (const 0))
  exact (a.prod (replicate u (const (encOut := encRat) 0))).prod c

theorem explicitRow_time : ComputableInPolyTime (fun x : Input × (ℕ × ℕ) => explicitRow x.1 x.2)
    (encProd inputEnc (encProd encUnary encUnary)) linearRowEnc := by
  let p := fst inputEnc (encProd encUnary encUnary)
  let r := snd inputEnc (encProd encUnary encUnary)
  have g := graph_time.comp p
  have m := (length_list edgeEnc).comp g.snd'
  have u := (length_list maskEnc).comp (regions_time.comp p)
  have z := replicate m (const (encOut := encRat) 0)
  have i := u.prod r.snd'
  have un := unitVec_time.comp (i.prod (const (-1:ℚ)))
  have up := unitVec_time.comp (i.prod (const (1:ℚ)))
  have mm := (rat_natCast.comp unary_to_binary).comp m
  have cut := cutMask_time.comp (g.prod (listGetDWithInput (regions_time.comp p) r.snd' []))
  have a := maskVec_time.comp (cut.prod (const (1:ℚ)))
  refine ((r.fst'.decide_eq' (const 1)).ite ((z.prod un).prod (const 0))
    ((r.fst'.decide_eq' (const 2)).ite ((z.prod up).prod mm)
      ((r.fst'.decide_eq' (const 3)).ite ((a.prod un).prod (const 2))
        (((lengths_time.comp p).prod (tolls_time.comp p)).prod (threshold_time.comp p))))).of_enc_eq ?_
  intro x
  simp [explicitRow,Function.comp_apply]

theorem linearRow_time : ComputableInPolyTime (fun x : Input × Row => linearRow x.1 x.2)
    (encProd inputEnc rowEnc) linearRowEnc :=
  sumElimWithInput (snd _ _)
    (boxOddRow_time.comp ((fst (encProd inputEnc rowEnc) RuntimeOddCut.rowEnc).fst'.prod (snd _ _)))
    (explicitRow_time.comp ((fst (encProd inputEnc rowEnc) (encProd encUnary encUnary)).fst'.prod (snd _ _)))

theorem separateLinear_time : ComputableInPolyTime separateLinear inputEnc (encSilentOption linearRowEnc) := by
  let r := optionGetDWithInput separate_time (const (.inl ((false,false),0,[])))
  exact ((optionIsSome separate_time).ite
    ((optionSome linearRowEnc).comp (linearRow_time.comp (id'.prod r))) (const none)).of_enc_eq
    (fun p => by cases h : separate p <;> simp [separateLinear,h,Function.comp_apply])

end Time

#print axioms separateLinear_time
end PCTSP.RuntimeDiscountedSeparator
