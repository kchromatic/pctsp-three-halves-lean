module

public import PCTSP.RuntimeCopiesV9Defs

@[expose] public section

namespace PCTSP.RuntimeCopies
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut RuntimeGraphOps
set_option maxHeartbeats 4000000
theorem get_time : ComputableInPolyTime (fun z : Table × ℕ => get z.1 z.2)
    (encProd tableEnc encUnary) rowEnc := listGetDWithInput (fst _ _) (snd _ _) (false,[])

theorem next_time {γ : Type} {src : γ ↪ List Bool} {g : γ → Net} {v e : γ → ℕ}
    (hg : ComputableInPolyTime g src netEnc) (hv : ComputableInPolyTime v src encUnary)
    (he : ComputableInPolyTime e src encUnary) :
    ComputableInPolyTime (fun z => next (g z) (v z) (e z)) src encUnary := by
  have ab := (record_time.comp (hg.prod he)).fst'
  exact ((ab.fst'.decide_eq' hv).ite ab.snd' ab.fst').of_enc_eq fun _ => by simp [next]

theorem usable_time : ComputableInPolyTime (fun z : Query × ℕ => usable z.1 z.2)
    (encProd queryEnc encUnary) encBool := by
  let q := fst queryEnc encUnary
  let e := snd queryEnc encUnary
  let g := q.fst'.fst'.fst'
  let v := q.snd'
  have ab := (record_time.comp (g.prod e)).fst'
  have inc := bool_or.comp ((ab.fst'.decide_eq' v).prod (ab.snd'.decide_eq' v))
  have edge := listGetDWithInput q.fst'.fst'.snd' e false
  have found := (get_time.comp (q.fst'.snd'.prod (next_time g v e))).fst'
  exact bool_and.comp ((bool_and.comp (edge.prod inc)).prod found)

theorem probe_time : ComputableInPolyTime probe queryEnc (encSilentOption encUnary) :=
  findWithInput (test := usable) (range.comp ((length_list edgeEnc).comp (fst _ _).fst'.fst'.snd')) usable_time

theorem extend_time : ComputableInPolyTime extend queryEnc rowEnc := by
  let q := id' (encIn := queryEnc)
  let g := q.fst'.fst'.fst'
  let m := (length_list edgeEnc).comp g.snd'
  let old := get_time.comp (q.fst'.snd'.prod q.snd')
  have e := optionGetDWithInput probe_time (const 0)
  have new := (get_time.comp (q.fst'.snd'.prod (next_time g q.snd' e))).snd'
  have path := maskXor_time.comp ((fit_time m new).prod (singletonMask_time.comp (m.prod e)))
  have upd := ((optionIsSome probe_time).ite ((const (encOut := encBool) true).prod path)
    ((const (encOut := encBool) false).prod (emptyMask_time.comp m)))
  apply (old.fst'.ite ((const (encOut := encBool) true).prod (fit_time m old.snd')) upd).of_enc_eq
  intro z; cases h : probe z <;> simp [extend,Function.comp_apply,h]

theorem advance_time : ComputableInPolyTime (fun z : Layer => advance z.1 z.2) layerEnc tableEnc :=
  listTabulate (g := fun z i => extend (z,i)) (fst paramsEnc tableEnc).fst'.fst' extend_time

theorem initial_time : ComputableInPolyTime initial inputEnc tableEnc := by
  let p := fst inputEnc encUnary
  let i := snd inputEnc encUnary
  let m := (length_list edgeEnc).comp p.fst'.fst'.snd'
  exact listTabulate (fst paramsEnc maskEnc).fst'.fst'
    ((listGetDWithInput p.snd' i false).prod (emptyMask_time.comp m))

theorem extend_length (q : Query) : (extend q).2.length = q.1.1.1.2.length := by
  unfold extend
  dsimp only
  split
  · simp [fit]
  · split <;> simp [fit]

theorem advance_length (p : Params) (tab : Table) : (advance p tab).length = p.1.1 := by simp [advance]

theorem advance_size (p : Params) (tab : Table) : (tableEnc (advance p tab)).length ≤ p.1.1*(2*(3+3*p.1.2.length)+1) := by
  have h := length_encList_le rowEnc (advance p tab) (b := 3+3*p.1.2.length) (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    simp [rowEnc,RuntimePrune.mask_length_enc,extend_length]; omega)
  rwa [advance_length] at h

theorem initial_size (p : Input) : (tableEnc (initial p)).length ≤ p.1.1.1*(2*(3+3*p.1.1.2.length)+1) := by
  have h := length_encList_le rowEnc (initial p) (b := 3+3*p.1.1.2.length) (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    simp [rowEnc,RuntimePrune.mask_length_enc]; omega)
  simpa [initial] using h

theorem table_time : ComputableInPolyTime table inputEnc tableEnc := by
  let p := fst paramsEnc maskEnc
  let n := p.fst'.fst'
  let m := (length_list edgeEnc).comp p.fst'.snd'
  have width := unary_mul' n (unary_add' (unary_mul' (const 2) (unary_add' (const 3) (unary_mul' (const 3) m))) (const 1))
  exact iterateWith (step := advance) p n initial_time advance_time width.polyBounded
    (by intro z i _; cases i with
        | zero => exact initial_size z
        | succ i => rw [Function.iterate_succ_apply']; exact advance_size _ _)

theorem pick_time : ComputableInPolyTime (fun z : ((ℕ × Mask) × Table) × ℕ => pick z.1.1.1 z.1.1.2 z.1.2 z.2)
    (encProd (encProd (encProd encUnary maskEnc) tableEnc) encUnary) maskEnc := by
  let p := fst (encProd (encProd encUnary maskEnc) tableEnc) encUnary
  let i := snd (encProd (encProd encUnary maskEnc) tableEnc) encUnary
  exact (listGetDWithInput p.fst'.snd' i false).ite
    (fit_time p.fst'.fst' (get_time.comp (p.snd'.prod i)).snd') (emptyMask_time.comp p.fst'.fst')

abbrev combineInputEnc := encProd (encProd netEnc maskEnc) tableEnc

def combineStep (z : (Net × Mask) × Table) (s : Mask) (i : ℕ) : Mask :=
  maskXor s (pick z.1.1.2.length z.1.2 z.2 i)

theorem combineStep_time : ComputableInPolyTime (fun z : (((Net × Mask) × Table) × Mask) × ℕ => combineStep z.1.1 z.1.2 z.2)
    (encProd (encProd combineInputEnc maskEnc) encUnary) maskEnc := by
  let p := fst (encProd combineInputEnc maskEnc) encUnary
  let i := snd (encProd combineInputEnc maskEnc) encUnary
  let q := p.fst'
  have m := (length_list edgeEnc).comp q.fst'.fst'.snd'
  have pack := ((m.prod q.fst'.snd').prod q.snd').prod i
  exact maskXor_time.comp (p.snd'.prod (pick_time.comp pack))

theorem combine_time : ComputableInPolyTime (fun z : (Net × Mask) × Table => combine z.1.1 z.1.2 z.2)
    combineInputEnc maskEnc := by
  let p := id' (encIn := combineInputEnc)
  have xs := range.comp p.fst'.fst'.fst'
  have start := emptyMask_time.comp ((length_list edgeEnc).comp p.fst'.fst'.snd')
  exact foldlWith_of_bounded_growth (step := combineStep) p xs start combineStep_time
    (const 0 (encIn := combineInputEnc)).polyBounded
    (by intro z s i _; simp [combineStep])

theorem copies_time : ComputableInPolyTime copies (encProd inputEnc maskEnc) maskEnc := by
  let p := fst inputEnc maskEnc
  have pack : ComputableInPolyTime (fun z : Input × Mask => ((z.1.1.1,z.2),table z.1))
      (encProd inputEnc maskEnc) combineInputEnc := ((p.fst'.fst'.prod (snd _ _)).prod (table_time.comp p))
  exact combine_time.comp pack

#print axioms copies_time
end PCTSP.RuntimeCopies
