module

public import Uniform.Frontier.FlowProgram

@[expose] public section

/-!
Cost of residual edge tests and breadth-first search. An edge read
takes the signed sum of the first matching arc in each path. The
reachability mask is rebuilt with one bit per vertex at each layer.
-/
namespace WTAP.Frontier.Flow
open Turing.MultiTapeTM ComputableInPolyTime
open WTAP.Time.TCut.Flow (read signed delta can)

theorem arcs_time : ComputableInPolyTime arcs netEnc pathEnc := by
  have n := (length_list edgeEnc).comp (snd encUnary (encList edgeEnc))
  have k := snd netEnc encUnary
  exact flatMapWithInput (f := fun _ i => [(i,false),(i,true)]) (range.comp n)
    ((cons arcEnc).comp ((k.prod (const false)).prod
      ((cons arcEnc).comp ((k.prod (const true)).prod (const [])))))

theorem record_time :
    ComputableInPolyTime (fun z : Net × ℕ => record z.1 z.2)
      (encProd netEnc encUnary) edgeEnc :=
  listGetDWithInput (fst netEnc encUnary).snd' (snd _ _) ((0,0),0)

theorem endpoint_time :
    ComputableInPolyTime (fun z : Net × Arc => endpoint z.1 z.2)
      (encProd netEnc arcEnc) encUnary := by
  have a := snd netEnc arcEnc
  have r := (record_time.comp ((fst _ _).prod a.fst')).fst'
  exact a.snd'.ite r.snd' r.fst'

private theorem first_delta (P : List Arc) (d k : ℕ) :
    delta d P k = (P.find? fun a => decide (k = a.1)).elim 0 (fun a => signed d a.2) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    by_cases h : k = a.1 <;> simp [delta,h,ih]

theorem delta_time :
    ComputableInPolyTime (fun z : ℕ × Packet => delta z.2.1 z.2.2 z.1)
      (encProd encUnary packetEnc) encIntBin := by
  simp_rw [first_delta]
  have z := id' (encIn := encProd encUnary packetEnc)
  have f := findWithInput (test := fun x a => decide (x.1 = a.1)) z.snd'.snd'
    ((fst _ arcEnc).fst'.decide_eq' (snd _ _).fst')
  have d := intBin_natCast.comp (fst (encProd encUnary packetEnc) arcEnc).snd'.fst'
  exact optionElimWithInput (body := fun (x : ℕ × Packet) (a : Arc) => signed x.2.1 a.2) f (const 0)
    ((snd _ _).snd'.ite (intBin_neg.comp d) d)

private theorem read_sum (F : Ledger) (k : ℕ) :
    read F k = (F.map fun b => delta b.1 b.2 k).sum := by
  induction F with
  | nil => rfl
  | cons b F ih => simp [WTAP.Time.TCut.Flow.read,ih,add_comm]

theorem read_time :
    ComputableInPolyTime (fun z : Ledger × ℕ => read z.1 z.2)
      (encProd ledgerEnc encUnary) encIntBin := by
  simp_rw [read_sum]
  have x := fst (encProd ledgerEnc encUnary) packetEnc
  exact intBin_sum.comp (mapWithInput (f := fun (z : Ledger × ℕ) (b : Packet) => delta b.1 b.2 z.2)
    (fst _ _) (delta_time.comp (x.snd'.prod (snd _ _))))

theorem can_time :
    ComputableInPolyTime (fun p : Search × Arc =>
      decide (can (fun i => (record p.1.1.1 i).2) (read p.1.2.2) p.1.2.1 p.2))
      (encProd searchEnc arcEnc) encBool := by
  have z := fst searchEnc arcEnc
  have a := snd searchEnc arcEnc
  have w := intBin_natCast.comp (record_time.comp (z.fst'.fst'.prod a.fst')).snd'
  have d := intBin_natCast.comp z.snd'.fst'
  have u := read_time.comp (z.snd'.snd'.prod a.fst')
  apply (a.snd'.ite (intBin_le' (intBin_add' (intBin_neg.comp w) d) u)
    (intBin_le' (intBin_add' u d) w)).of_enc_eq
  intro p
  apply congrArg encBool
  apply Bool.eq_iff_iff.mpr
  cases h : p.2.2 <;> simp [can,h]

variable {γ : Type} {src : γ ↪ List Bool} {z : γ → Search} {A : γ → List Bool} {x : γ → ℕ}
    (hz : ComputableInPolyTime z src searchEnc) (hA : ComputableInPolyTime A src maskEnc)
    (hx : ComputableInPolyTime x src encUnary)

include hz hA hx in
theorem pred_time : ComputableInPolyTime (fun i => pred? (z i) (A i) (x i))
    src (encSilentOption arcEnc) := by
  have i := fst src arcEnc
  have a := snd src arcEnc
  have g := (hz.comp i).fst'.fst'
  have start := endpoint_time.comp (g.prod a)
  have stop := endpoint_time.comp (g.prod (a.fst'.prod (bool_not.comp a.snd')))
  have test := bool_and.comp ((listGetDWithInput (hA.comp i) start false).prod
    (stop.decide_eq' (hx.comp i)))
  exact findWithInput (test := fun i => enters (z i) (A i) (x i))
    (arcs_time.comp hz.fst'.fst') (bool_and.comp
      (test.prod (can_time.comp ((hz.comp i).prod a))))

theorem expand_time : ComputableInPolyTime (fun p : Search × List Bool => expand p.1 p.2)
    (encProd searchEnc maskEnc) maskEnc := by
  have q := fst (encProd searchEnc maskEnc) encUnary
  have i := snd (encProd searchEnc maskEnc) encUnary
  have h := optionIsSome (pred_time q.fst' q.snd' i)
  exact listTabulate (g := fun (z : Search × List Bool) i => z.2.getD i false || (pred? z.1 z.2 i).isSome)
    (fst searchEnc maskEnc).fst'.fst'.fst' (bool_or.comp
      ((listGetDWithInput q.snd' i false).prod h))

private theorem mask_bound (xs : List Bool) : (maskEnc xs).length = xs.length * 3 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [maskEnc,length_encList,List.map_cons,List.sum_cons,encBool_apply,List.length_cons,
      List.length_nil] at ih ⊢
    omega

include hz hx in
theorem reach_time :
    ComputableInPolyTime (fun i => reach (z i) (x i)) src maskEnc := by
  have n := hz.fst'.fst'.fst'
  have s := hz.fst'.snd'.fst'
  have init := listTabulate (g := fun j x => decide (x = (z j).1.2.1)) n
    ((snd src encUnary).decide_eq' (s.comp (fst _ _)))
  refine iterateWith_of_bounded_growth (step := expand) hz hx init expand_time
    (n.polyBounded.mul (.const 3)) ?_
  intro i state
  rw [mask_bound,expand,List.length_map,List.length_range]
  exact Nat.le_add_left _ _

theorem shore_time : ComputableInPolyTime shore searchEnc maskEnc :=
  reach_time id' (id' (encIn := searchEnc)).fst'.fst'.fst'

#print axioms shore_time
end WTAP.Frontier.Flow
