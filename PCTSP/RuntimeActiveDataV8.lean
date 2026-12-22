module

public import PCTSP.RuntimeOddCutAdapterV8
public import PCTSP.RuntimeKernelBridgeV8

@[expose] public section

/-! Concrete active-row data and cost orientation. The matrix contains
only signed 0/1 coefficients. Costs are put on the integer grid once,
before the loop; orientation is one signed dot product. -/
namespace PCTSP.RuntimeActiveData
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow
open PCTSP.RuntimeOddCut
abbrev RowInput := Net × Row
abbrev rowInputEnc := encProd netEnc rowEnc
abbrev MatrixInput := Net × List Row
abbrev matrixInputEnc := encProd netEnc (encList rowEnc)
abbrev intListEnc := encList encIntBin

def coefficient (net : Net) (r : Row) (i : ℕ) : ℤ :=
  if r.1.1 then
    let ends := (record net i).1
    if r.2.2.getD ends.1 false != r.2.2.getD ends.2 false then 1 else 0
  else if i = r.2.1 then
    if r.1.2 then -1 else 1
  else 0

def constant (r : Row) : ℤ :=
  if r.1.1 then -1 else if r.1.2 then 1 else 0

def rowPoint (net : Net) (r : Row) : Point :=
  (constant r, (List.range net.2.length).map fun i => coefficient net r i)

def matrix (p : MatrixInput) : RuntimeKernel.Input :=
  (p.1.2.length,p.2.map fun r => (rowPoint p.1 r).2)

def tangent (p : MatrixInput) : List ℤ := RuntimeKernel.tangent (matrix p)

theorem coefficient_time :
    ComputableInPolyTime (fun z : RowInput × ℕ => coefficient z.1.1 z.1.2 z.2)
      (encProd rowInputEnc encUnary) encIntBin := by
  let p := fst rowInputEnc encUnary
  let i := snd rowInputEnc encUnary
  have ends := (record_time.comp (p.fst'.prod i)).fst'
  have shore := p.snd'.snd'.snd'
  have b1 := listGetDWithInput shore ends.fst' false
  have b2 := listGetDWithInput shore ends.snd' false
  have cmp := bool_not.comp (b1.decide_eq' b2)
  have cut := cmp.ite (const (encOut := encIntBin) (1:ℤ)) (const 0)
  have box := (i.decide_eq' p.snd'.snd'.fst').ite
    (p.snd'.fst'.snd'.ite (const (encOut := encIntBin) (-1:ℤ)) (const 1)) (const 0)
  exact (p.snd'.fst'.fst'.ite cut box).of_enc_eq fun _ => by simp [coefficient,ne_eq]

theorem constant_time : ComputableInPolyTime constant rowEnc encIntBin := by
  have p := id' (encIn := rowEnc)
  exact (p.fst'.fst'.ite (const (encOut := encIntBin) (-1:ℤ)) (p.fst'.snd'.ite (const 1) (const 0))).of_enc_eq fun _ => by simp [constant]

theorem rowPoint_time :
    ComputableInPolyTime (fun p : RowInput => rowPoint p.1 p.2) rowInputEnc pointEnc := by
  have p := id' (encIn := rowInputEnc)
  exact (constant_time.comp p.snd').prod
    (listTabulate (g := fun z i => coefficient z.1 z.2 i)
      ((length_list edgeEnc).comp p.fst'.snd') coefficient_time)

theorem matrix_time : ComputableInPolyTime matrix matrixInputEnc RuntimeKernel.inputEnc := by
  have p := id' (encIn := matrixInputEnc)
  have p' := fst matrixInputEnc rowEnc
  have r := snd matrixInputEnc rowEnc
  exact ((length_list edgeEnc).comp p.fst'.snd').prod
    (mapWithInput p.snd' ((rowPoint_time.comp (p'.fst'.prod r)).snd'))

theorem tangent_time : ComputableInPolyTime tangent matrixInputEnc intListEnc :=
  RuntimeKernel.tangent_time.comp matrix_time

def dot (c v : List ℤ) : ℤ :=
  ((List.range c.length).map fun i => c.getD i 0 * v.getD i 0).sum

def orient (c v : List ℤ) : List ℤ :=
  if dot c v < 0 then v.map (fun x => -x) else v

abbrev orientEnc := encProd intListEnc intListEnc

theorem dot_time :
    ComputableInPolyTime (fun p : List ℤ × List ℤ => dot p.1 p.2) orientEnc encIntBin := by
  have a := id' (encIn := orientEnc)
  have p := fst orientEnc encUnary
  have i := snd orientEnc encUnary
  exact intBin_sum.comp (listTabulate (g := fun z j => z.1.getD j 0 * z.2.getD j 0)
    ((length_list encIntBin).comp a.fst')
    (intBin_mul' (listGetDWithInput p.fst' i 0) (listGetDWithInput p.snd' i 0)))

theorem orient_time :
    ComputableInPolyTime (fun p : List ℤ × List ℤ => orient p.1 p.2) orientEnc intListEnc := by
  have p := id' (encIn := orientEnc)
  exact ((intBin_lt' dot_time (const 0)).ite
    ((map (intBin_neg.comp id')).comp p.snd') p.snd').of_enc_eq fun _ => by simp [orient,Function.comp_def]

/-- Exact, common-scale integer objective; no unit-cost rational
arithmetic is assumed. The implementation and its time proof come from
the WTAP denominator-clearing routine. -/
abbrev clearCosts := WTAP.Frontier.Active.clear

theorem clearCosts_time : ComputableInPolyTime clearCosts (encList encRat) intListEnc :=
  WTAP.Frontier.Active.clear_time

section Bridge
open Finset PCTSP.Model ActiveJoin
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (T : Finset V) (ht : Even T.card)
    (v : V ≃ Fin n) (k : E ≃ Fin m)

/-- This is the exact shape emitted by the raw separator. -/
def encodeRow (r : ActiveJoin.Row T E) : RuntimeOddCut.Row :=
  match r with
  | .lower e => ((false,false),(k e).val,[])
  | .upper e => ((false,true),(k e).val,[])
  | .cut S _ => ((true,false),0,mask v S)

omit [Fintype E] [DecidableEq E] in
theorem decode_encode (r : ActiveJoin.Row T E) :
    decode T v k (encodeRow T v k r) = some r := by
  cases r with
  | lower e => simp [encodeRow,decode]
  | upper e => simp [encodeRow,decode]
  | cut S hs => simp [encodeRow,decode,hs]

abbrev net := encode (asWTAP g T ht) (fun _ => 0) v k

omit [Fintype V] in
theorem coefficient_spec (r : ActiveJoin.Row T E) (e : E) :
    coefficient (net g T ht v k) (encodeRow T v k r) (k e).val =
      RuntimeKernel.coeff g r e := by
  cases r with
  | lower i =>
    simp [coefficient,encodeRow,RuntimeKernel.coeff,← Fin.ext_iff]
  | upper i =>
    simp [coefficient,encodeRow,RuntimeKernel.coeff,← Fin.ext_iff]
  | cut S hs =>
    simp [coefficient,encodeRow,record_spec,asWTAP,mask,RuntimeKernel.coeff,Graph.cut]
    by_cases ha : g.a e ∈ S <;> by_cases hb : g.b e ∈ S <;> simp [ha,hb]

omit [Fintype V] in
theorem rowPoint_spec (r : ActiveJoin.Row T E) :
    (rowPoint (net g T ht v k) (encodeRow T v k r)).2 =
      List.ofFn fun i => RuntimeKernel.coeff g r (k.symm i) := by
  unfold rowPoint
  simp only [encode_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  rw [coefficient_spec,k.symm_apply_apply]

omit [Fintype V] in
theorem matrix_spec (rs : List (ActiveJoin.Row T E)) :
    matrix (net g T ht v k,rs.map (encodeRow T v k)) = RuntimeKernel.rows g k.symm rs := by
  simp only [matrix,encode_length,RuntimeKernel.rows,List.map_map,Prod.mk.injEq,true_and]
  apply List.map_congr_left
  intro r _
  exact rowPoint_spec g T ht v k r

omit [Fintype V] in
theorem tangent_spec (rs : List (ActiveJoin.Row T E)) :
    tangent (net g T ht v k,rs.map (encodeRow T v k)) =
      List.ofFn fun i => RuntimeKernel.typedKernel g k.symm rs (k.symm i) := by
  rw [tangent,matrix_spec]
  unfold RuntimeKernel.tangent RuntimeKernel.typedKernel
  apply WTAP.Frontier.Codec.tabulate
  intro i
  let p := RuntimeKernel.rows g k.symm rs
  let j : Fin m := ⟨i.val, i.isLt⟩
  change (WTAP.Frontier.Active.kernel (RuntimeKernel.table p)).getD j.val 0 =
    (RuntimeKernel.tangent p).getD (k (k.symm j)).val 0
  rw [k.apply_symm_apply]
  exact (RuntimeKernel.tangent_get p ⟨j.val,j.isLt⟩).symm

/-- Cost vector clearing is exact with common positive scale. -/
def costList (c : E → ℚ) : List ℚ := List.ofFn fun i => c (k.symm i)

omit [Fintype V] [DecidableEq E] in
theorem dot_cleared (c : E → ℚ) (d : E → ℤ) :
    (dot (clearCosts (costList k c)) (List.ofFn fun i => d (k.symm i)) : ℚ) =
      (WTAP.Frontier.scale (costList k c) : ℚ)*cost c (fun e => (d e : ℚ)) := by
  let L := costList k c
  have hh : (clearCosts L).length = m := by simp [clearCosts,WTAP.Frontier.Active.clear,L,costList]
  have he : (List.range m).map (fun i =>
      (clearCosts L).getD i 0 * (List.ofFn (fun j => d (k.symm j))).getD i 0) =
      List.ofFn (fun i => (clearCosts L).getD i.val 0 * d (k.symm i)) := by
    apply WTAP.Frontier.Codec.tabulate
    intro i
    simp
  rw [dot,hh,he,List.sum_ofFn,Int.cast_sum]
  simp only [Int.cast_mul,WTAP.Frontier.Active.clear_get]
  have hg (i : Fin m) : L.getD i.val 0 = c (k.symm i) := by simp [L,costList]
  simp only [hg,mul_assoc,← mul_sum]
  congr 1
  exact k.symm.sum_comp (fun e => c e * (d e : ℚ))

omit [Fintype V] [DecidableEq E] in
theorem orient_spec (c : E → ℚ) (d : E → ℤ) :
    orient (clearCosts (costList k c)) (List.ofFn fun i => d (k.symm i)) =
      List.ofFn fun i => ActiveJoin.orient c d (k.symm i) := by
  have hh := dot_cleared k c d
  have hp : (0:ℚ) < (WTAP.Frontier.scale (costList k c) : ℚ) := by
    exact_mod_cast (WTAP.Frontier.scale_spec (costList k c)).1
  have hsign : dot (clearCosts (costList k c)) (List.ofFn fun i => d (k.symm i)) < 0 ↔
      cost c (fun e => (d e : ℚ)) < 0 := by
    rw [← Int.cast_lt (R := ℚ),Int.cast_zero,hh]
    constructor
    · intro h
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg hp.le hn)) h
    · exact mul_neg_of_pos_of_neg hp
  simp only [orient,ActiveJoin.orient,hsign]
  split <;> simp [List.map_ofFn,Function.comp_def]

end Bridge

end PCTSP.RuntimeActiveData

#print axioms PCTSP.RuntimeActiveData.matrix_time
#print axioms PCTSP.RuntimeActiveData.orient_time
#print axioms PCTSP.RuntimeActiveData.tangent_spec
#print axioms PCTSP.RuntimeActiveData.orient_spec
