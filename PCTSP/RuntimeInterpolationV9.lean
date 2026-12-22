module

public import PCTSP.RuntimeCompactTapeSpecV8
public import PCTSP.ExecutableLoopV6
public import PCTSP.RuntimeGrowthV8
public import PCTSP.RuntimeV6

@[expose] public section

namespace PCTSP.RuntimeInterpolation
set_option maxHeartbeats 1500000
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow
open WTAP.Frontier.ParityCut
abbrev Vec := List ℚ
abbrev vecEnc := encList encRat
abbrev GraphData := Net × List Mask
abbrev graphEnc := encProd netEnc (encList maskEnc)
abbrev Data := GraphData × Vec
abbrev dataEnc := encProd graphEnc vecEnc
abbrev State := Vec × (Bool × Mask)
abbrev stateEnc := encProd vecEnc (encProd encBool maskEnc)

def toInput (p : Data) : RuntimeCompactTape.Input :=
  ((p.1.1,[]),(p.1.2,([],p.2)))

def indicator (m : ℕ) (J : Mask) : Vec :=
  (List.range m).map fun i => if J.getD i false then 1 else 0

def massAt (p : Data) (i : ℕ) : ℚ := RuntimeCompactTape.cutMass (toInput p) i
abbrev StopInput := Data × Mask
abbrev stopEnc := encProd dataEnc maskEnc

def candidate (p : StopInput) (i : ℕ) : ℚ :=
  let a := massAt p.1 i
  let b := massAt (p.1.1,indicator p.1.1.1.2.length p.2) i
  if 2 < a ∧ b = 0 then 1 - 2/a else 1

def stop (p : StopInput) : ℚ :=
  ((List.range p.1.1.2.length).map (candidate p)).foldl min 1

def mix (p : StopInput) (t : ℚ) : Vec :=
  (List.range p.1.1.1.2.length).map fun i =>
    (1-t)*p.1.2.getD i 0 + t*(if p.2.getD i false then 1 else 0)

theorem toInput_time : ComputableInPolyTime toInput dataEnc RuntimeCompactTape.inputEnc := by
  let p := id' (encIn := dataEnc)
  exact (p.fst'.fst'.prod (const [])).prod (p.fst'.snd'.prod ((const []).prod p.snd'))

theorem indicator_time : ComputableInPolyTime (fun p : ℕ × Mask => indicator p.1 p.2)
    (encProd encUnary maskEnc) vecEnc := by
  let p := fst (encProd encUnary maskEnc) encUnary
  let i := snd (encProd encUnary maskEnc) encUnary
  exact listTabulate (fst _ _) ((listGetDWithInput p.snd' i false).ite (const 1) (const 0))

theorem massAt_time : ComputableInPolyTime (fun p : Data × ℕ => massAt p.1 p.2)
    (encProd dataEnc encUnary) encRat :=
  RuntimeCompactTape.cutMass_time.comp ((toInput_time.comp (fst _ _)).prod (snd _ _))

theorem candidate_time : ComputableInPolyTime (fun p : StopInput × ℕ => candidate p.1 p.2)
    (encProd stopEnc encUnary) encRat := by
  let p := fst stopEnc encUnary
  let i := snd stopEnc encUnary
  have a := massAt_time.comp (p.fst'.prod i)
  have m := (length_list edgeEnc).comp p.fst'.fst'.fst'.snd'
  have ind := indicator_time.comp (m.prod p.snd')
  have b := massAt_time.comp ((p.fst'.fst'.prod ind).prod i)
  have good := bool_and' (rat_lt' (const 2) a) (b.decide_eq' (const 0))
  exact (good.ite (rat_sub' (const 1) (rat_div' (const 2) a)) (const 1)).of_enc_eq
    fun _ => by simp [candidate,Function.comp_def,Bool.and_eq_true]

theorem stop_time : ComputableInPolyTime stop stopEnc encRat := by
  let p := id' (encIn := stopEnc)
  have n := (length_list maskEnc).comp p.fst'.fst'.snd'
  exact rat_listMinD.comp ((const 1).prod (listTabulate n candidate_time))

theorem mix_time : ComputableInPolyTime (fun p : StopInput × ℚ => mix p.1 p.2)
    (encProd stopEnc encRat) vecEnc := by
  let p := fst (encProd stopEnc encRat) encUnary
  let i := snd (encProd stopEnc encRat) encUnary
  have z := listGetDWithInput p.fst'.fst'.snd' i (0:ℚ)
  have j := (listGetDWithInput p.fst'.snd' i false).ite (const (encOut := encRat) 1) (const 0)
  have f := rat_add' (rat_mul' (rat_sub' (const 1) p.snd') z) (rat_mul' p.snd' j)
  exact listTabulate ((length_list edgeEnc).comp (id' (encIn := encProd stopEnc encRat)).fst'.fst'.fst'.fst'.snd') f

section Loop
variable {α : Type} (aEnc : α ↪ List Bool)
abbrev Params (α : Type) := α × GraphData
abbrev paramsEnc := encProd aEnc graphEnc
abbrev Pick (α : Type) := Params α → Vec → Mask
abbrev Input (α : Type) := Params α × Vec
abbrev inputEnc := encProd (paramsEnc aEnc) vecEnc

def propose (pick : Pick α) (p : Params α) (s : State) : State :=
  if s.2.1 then s else
  let J := pick p s.1
  let r := ((p.2,s.1),J)
  let t := stop r
  if t = 1 then ([],(true,J)) else (mix r t,(false,[]))

def guard (B : ℕ) (s q : State) : State :=
  if (stateEnc q).length ≤ B then q else s

def advance (pick : Pick α) (p : Params α × ℕ) (s : State) : State :=
  guard p.2 s (propose pick p.1 s)

def width (p : Input α) : ℕ :=
  let m := p.1.2.1.2.length
  let f := p.1.2.2.length+1
  100*(m+1)*(m*((vecEnc p.2).length+f)+10)

def fuel (p : Input α) : ℕ := p.1.2.2.length+1

def solve (pick : Pick α) (p : Input α) : State :=
  ((advance pick (p.1,width p))^[fuel p]) (RuntimeJoinInput.clipped p.2,(false,[]))

theorem propose_time {pick : Pick α} (hp : ComputableInPolyTime
    (fun p : Params α × Vec => pick p.1 p.2) (inputEnc aEnc) maskEnc) :
    ComputableInPolyTime (fun p : Params α × State => propose pick p.1 p.2)
      (encProd (paramsEnc aEnc) stateEnc) stateEnc := by
  let p := fst (paramsEnc aEnc) stateEnc
  let s := snd (paramsEnc aEnc) stateEnc
  have j := hp.comp (p.prod s.fst')
  have r := (p.snd'.prod s.fst').prod j
  have t := stop_time.comp r
  exact (s.snd'.fst'.ite s ((t.decide_eq' (const 1)).ite
    ((const []).prod ((const true).prod j))
    ((mix_time.comp (r.prod t)).prod (const (false,[]))))).of_enc_eq
    fun _ => by simp [propose,Function.comp_def]

theorem guard_time {γ : Type} {src : γ ↪ List Bool} {B : γ → ℕ} {s q : γ → State}
    (hB : ComputableInPolyTime B src encUnary) (hs : ComputableInPolyTime s src stateEnc)
    (hq : ComputableInPolyTime q src stateEnc) :
    ComputableInPolyTime (fun p => guard (B p) (s p) (q p)) src stateEnc := by
  have enc : ComputableInPolyTime (fun w => stateEnc w) stateEnc encBits := .of_eq fun _ => rfl
  exact ((unary_le' ((length encBool).comp (enc.comp hq)) hB).ite hq hs).of_enc_eq
    fun _ => by simp [guard,Function.comp_def]

theorem advance_time {pick : Pick α} (hp : ComputableInPolyTime
    (fun p : Params α × Vec => pick p.1 p.2) (inputEnc aEnc) maskEnc) :
    ComputableInPolyTime (fun p : (Params α × ℕ) × State => advance pick p.1 p.2)
      (encProd (encProd (paramsEnc aEnc) encUnary) stateEnc) stateEnc := by
  let p := fst (encProd (paramsEnc aEnc) encUnary) stateEnc
  let s := snd (encProd (paramsEnc aEnc) encUnary) stateEnc
  exact guard_time p.snd' s ((propose_time aEnc hp).comp (p.fst'.prod s))

theorem width_time : ComputableInPolyTime (width (α := α)) (inputEnc aEnc) encUnary := by
  let p := id' (encIn := inputEnc aEnc)
  have m := (length_list edgeEnc).comp p.fst'.snd'.fst'.snd'
  have f := unary_add' ((length_list maskEnc).comp p.fst'.snd'.snd') (const 1)
  have b := RuntimeJoinInput.bits_time.comp p.snd'
  exact unary_mul' (unary_mul' (const 100) (unary_add' m (const 1)))
    (unary_add' (unary_mul' m (unary_add' b f)) (const 10))

theorem fuel_time : ComputableInPolyTime (fuel (α := α)) (inputEnc aEnc) encUnary :=
  unary_add' ((length_list maskEnc).comp (id' (encIn := inputEnc aEnc)).fst'.snd'.snd') (const 1)

theorem advance_bound (pick : Pick α) (p : Params α × ℕ) (s : State) :
    (stateEnc (advance pick p s)).length ≤ (stateEnc s).length+p.2 := by
  unfold advance guard
  split <;> omega

theorem solve_time {pick : Pick α} (hp : ComputableInPolyTime
    (fun p : Params α × Vec => pick p.1 p.2) (inputEnc aEnc) maskEnc) :
    ComputableInPolyTime (solve pick) (inputEnc aEnc) stateEnc := by
  let p := id' (encIn := inputEnc aEnc)
  exact iterateWith_of_bounded_growth (step := advance pick) (p.fst'.prod (width_time aEnc))
    (fuel_time aEnc) ((RuntimeJoinInput.clipped_time.comp p.snd').prod (const (false,[])))
    (advance_time aEnc hp) (width_time aEnc).polyBounded (fun _ _ => advance_bound _ _ _)

end Loop
end PCTSP.RuntimeInterpolation

namespace PCTSP.RuntimeInterpolation
open Turing.MultiTapeTM WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model DiscountedV6 Growth

section Semantics
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ} (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
abbrev values := RuntimeActiveData.costList k

def graphPack (U : List (Finset V)) : GraphData :=
  ((nv,List.ofFn fun i => (((v (g.a (k.symm i))).val,(v (g.b (k.symm i))).val),0)),U.map (mask v))

@[simp] theorem graphPack_m (U : List (Finset V)) : (graphPack g v k U).1.2.length = ne := by
  simp [graphPack]

@[simp] theorem graphPack_f (U : List (Finset V)) : (graphPack g v k U).2.length = U.length := by
  simp [graphPack]

theorem massAt_spec (U : List (Finset V)) (z : E → ℚ) (i : Fin U.length) :
    massAt (graphPack g v k U,values k z) i.val = mass z (g.cut U[i.val]) := by
  exact RuntimeCompactTape.mass_pack g ∅ v k U (fun _ => 0) z i

theorem indicator_spec (J : Finset E) : indicator ne (mask k J) = values k (ind J) := by
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  change (if (mask k J).getD (k e).val false then (1:ℚ) else 0) = _
  rw [mask_get]
  simp [values,RuntimeActiveData.costList,ind]

theorem candidate_spec (U : List (Finset V)) (z : E → ℚ) (J : Finset E) (i : Fin U.length) :
    candidate ((graphPack g v k U,values k z),mask k J) i.val =
      if 2 < mass z (g.cut U[i.val]) ∧ mass (ind J) (g.cut U[i.val]) = 0 then
        1 - 2 / mass z (g.cut U[i.val]) else 1 := by
  unfold candidate
  simp only [graphPack_m,indicator_spec,massAt_spec]

private theorem fold_min_le (xs : List ℚ) (a : ℚ) :
    xs.foldl min a ≤ a ∧ ∀ x ∈ xs, xs.foldl min a ≤ x := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h0,h1⟩ := ih (min a x)
    refine ⟨h0.trans (min_le_left _ _),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact h0.trans (min_le_right _ _)
    · exact h1 _ hy

private theorem le_fold_min (xs : List ℚ) (a b : ℚ) (ha : b ≤ a)
    (hx : ∀ x ∈ xs, b ≤ x) : b ≤ xs.foldl min a := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih _ (le_min ha (hx _ (by simp))) (fun y hy => hx _ (by simp [hy]))

theorem stop_spec (U : List (Finset V)) (z : E → ℚ) (J : Finset E) :
    stop ((graphPack g v k U,values k z),mask k J) =
      stopTime g U.toFinset z J := by
  let xs := (List.range U.length).map (candidate ((graphPack g v k U,values k z),mask k J))
  have raw : stop ((graphPack g v k U,values k z),mask k J) = xs.foldl min 1 := by
    simp [stop,xs]
  rw [raw]
  obtain ⟨ha,hx⟩ := fold_min_le xs 1
  apply le_antisymm
  · apply Finset.le_min'
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact ha
    · obtain ⟨C,hC,rfl⟩ := mem_image.mp hq
      obtain ⟨hC,hCz,hCJ⟩ := mem_filter.mp hC
      obtain ⟨i,hi,hie⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hC)
      have hm : candidate ((graphPack g v k U,values k z),mask k J) i ∈ xs :=
        List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
      have hh := hx _ hm
      rw [candidate_spec g v k U z J ⟨i,hi⟩,hie,if_pos ⟨hCz,hCJ⟩] at hh
      exact hh
  · apply le_fold_min xs 1 _ stopTime_le_one
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have hi' := List.mem_range.mp hi
    rw [candidate_spec g v k U z J ⟨i,hi'⟩]
    split
    · rename_i h
      exact Finset.min'_le _ _ (mem_insert_of_mem (mem_image.mpr
        ⟨U[i],mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hi'),h⟩,rfl⟩))
    · exact stopTime_le_one

theorem mix_spec (U : List (Finset V)) (z : E → ℚ) (J : Finset E) (t : ℚ) :
    mix ((graphPack g v k U,values k z),mask k J) t =
      values k (Interpolation.mix z (ind J) t) := by
  unfold mix
  rw [graphPack_m]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  change (1-t)*(values k z).getD (k e).val 0 + t*(if (mask k J).getD (k e).val false then 1 else 0) = _
  rw [mask_get]
  simp [values,RuntimeActiveData.costList,Interpolation.mix,ind]

end Semantics
end PCTSP.RuntimeInterpolation

namespace PCTSP.RuntimeInterpolation
set_option maxHeartbeats 1500000
open Turing.MultiTapeTM WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model DiscountedV6 Growth

section Width
variable {E : Type} [DecidableEq E] [Fintype E] {ne : ℕ} (k : E ≃ Fin ne)

/-- A bound on actual encoded length, not only mathematical magnitudes. -/
theorem vector_length {z : E → ℚ} {b : ℕ} (h : ∀ e, InputBits b (z e)) :
    (vecEnc (values k z)).length ≤ ne*(6*b+7) := by
  have hh : ∀ q ∈ values k z, (encRat q).length ≤ 3*b+3 := by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    obtain ⟨a,d⟩ := h (k.symm i)
    have ha := Nat.size_le.mpr a
    have hd := Nat.size_le.mpr d
    rw [length_encRat]
    omega
  have hs : ((values k z).map (fun q => (encRat q).length)).sum ≤ ne*(3*b+3) := by
    have hsum := List.sum_le_card_nsmul ((values k z).map fun q => (encRat q).length)
      (3*b+3) (fun x hx => by obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx; exact hh q hq)
    simpa [values,RuntimeActiveData.costList] using hsum
  rw [vecEnc,Cslib.Encoding.length_encList]
  have he : (values k z).length = ne := List.length_ofFn
  rw [he]
  nlinarith only [hs]

theorem pending_length {z : E → ℚ} {b D : ℕ} (hd : 0 < D) (hb : D ≤ 2^b)
    (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (hg : ∀ e, Grid D (z e)) :
    (stateEnc (values k z,(false,[]))).length ≤ 20*(ne+1)*(b+10) := by
  have h := vector_length k (fun e => ExecutableGrowthV8.fits_inputBits
    (Interpolation.grid_fits hd hb (hz e) (hg e)))
  have he : (stateEnc (values k z,(false,[]))).length =
      2*(vecEnc (values k z)).length+4 := by
    rw [stateEnc,length_encProd,length_encProd]
    rfl
  rw [he]
  nlinarith only [h, Nat.zero_le ne, Nat.zero_le b]

theorem finished_length (J : Finset E) (b : ℕ) :
    (stateEnc ([],(true,mask k J))).length ≤ 20*(ne+1)*(b+10) := by
  have hm (xs : Mask) : (maskEnc xs).length = 3*xs.length := by
    rw [maskEnc,Cslib.Encoding.length_encList]
    have hsum : (xs.map fun x => (encBool x).length).sum = xs.length := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
        cases x <;> change 1 + xs.length = xs.length + 1 <;> omega
    omega
  have h : (maskEnc (mask k J)).length = 3*ne := by
    rw [hm]
    simp [mask]
  have he : (stateEnc ([],(true,mask k J))).length = 4+(maskEnc (mask k J)).length := by
    rw [stateEnc,length_encProd,length_encProd]
    change 1 + (3 + (maskEnc (mask k J)).length) = 4+(maskEnc (mask k J)).length
    omega
  rw [he,h]
  nlinarith only [Nat.zero_le ne,Nat.zero_le b]

theorem inputBits_length (z : E → ℚ) (e : E) :
    InputBits (vecEnc (values k z)).length (z e) := by
  have hm : z e ∈ values k z := List.mem_ofFn.mpr ⟨k e,by simp⟩
  have hs : (encRat (z e)).length ≤ (vecEnc (values k z)).length := by
    rw [vecEnc,Cslib.Encoding.length_encList]
    have h := List.single_le_sum (M := ℕ) (l := (values k z).map fun q => (encRat q).length)
      (fun _ _ => Nat.zero_le _) ((encRat (z e)).length) (List.mem_map.mpr ⟨_,hm,rfl⟩)
    omega
  exact ⟨(natAbs_num_lt_two_pow_length_encRat _).trans_le (Nat.pow_le_pow_right (by decide) hs),
    (den_lt_two_pow_length_encRat _).trans_le (Nat.pow_le_pow_right (by decide) hs)⟩

end Width
end PCTSP.RuntimeInterpolation

namespace PCTSP.RuntimeInterpolation
set_option maxHeartbeats 1500000
open Turing.MultiTapeTM WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model DiscountedV6 Growth Interpolation

section Iteration
variable {α V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ} (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (a : α) (U : List (Finset V)) (T : Finset V) (l : E → ℚ) (w : Finset V → ℚ)
variable (pick : Pick α)

def PickCorrect : Prop :=
  ∀ z, admissible g T z → ∃ J : Finset E,
    pick (a,graphPack g v k U) (values k z) = mask k J ∧
    direction g T l U.toFinset (canonicalHeavy g U.toFinset z) w z J ∧ Minimal g T J

theorem iterate_spec (rule : PickCorrect g v k a U T l w pick)
    (ht : ∀ C ∈ U.toFinset, Disjoint T C) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (B f b D : ℕ) {z : E → ℚ} (hz : admissible g T z)
    (hd : 0 < D) (hb : D ≤ 2^b) (hg : ∀ e, Grid D (z e))
    (hf : U.toFinset.card - (low g U.toFinset z).card < f)
    (hB : 20*(ne+1)*(b+ne*f+10) ≤ B) :
    ∃ n J, ((advance pick ((a,graphPack g v k U),B))^[f]) (values k z,(false,[])) =
      ([],(true,mask k J)) ∧ ExactExecution g T l U.toFinset w z n J ∧ n ≤ f := by
  induction f generalizing z b D with
  | zero => omega
  | succ f ih =>
    obtain ⟨J,hpick,hdir,hmin⟩ := rule z hz
    obtain ⟨_,hstop,hfeas,_,hprogress⟩ := stopTime_guarantee hdir hz ht hw
    rw [Function.iterate_succ_apply]
    have hprop (q : ℚ) (hq : q = stopTime g U.toFinset z J) :
        propose pick (a,graphPack g v k U) (values k z,(false,[])) =
        if q = 1 then ([],(true,mask k J)) else
          (values k (Interpolation.mix z (ind J) q),(false,[])) := by
      simp only [propose,Bool.false_eq_true,ite_false,hpick,stop_spec,← hq,mix_spec]
    have hp := hprop _ rfl
    by_cases h : stopTime g U.toFinset z J = 1
    · have hdone : (stateEnc ([],(true,mask k J))).length ≤ B := by
        apply (finished_length k J b).trans
        exact (Nat.mul_le_mul_left _ (by omega : b+10 ≤ b+ne*(f+1)+10)).trans hB
      have ha : advance pick ((a,graphPack g v k U),B) (values k z,(false,[])) =
          ([],(true,mask k J)) := by
        simp only [advance,guard,hp,h,ite_true,hdone]
      have hfix : advance pick ((a,graphPack g v k U),B) ([],(true,mask k J)) =
          ([],(true,mask k J)) := by simp [advance,guard,propose]
      rw [ha,Function.iterate_fixed hfix]
      exact ⟨1,J,rfl,.finish hdir hmin h,by omega⟩
    · have hlt : stopTime g U.toFinset z J < 1 := lt_of_le_of_ne hstop h
      obtain ⟨C,hC,hzi,hzero,he⟩ := stopTime_event hlt
      obtain ⟨A,hA,hAB,hAg⟩ := Interpolation.denominator hd hz hg hzi
        (by rw [hzero]; norm_num) he
      have hm : Fintype.card E = ne := (Fintype.card_congr k).trans (Fintype.card_fin _)
      have hAb : A ≤ 2^(b+ne) := by
        rw [hm] at hAB
        rw [pow_add]
        exact hAB.trans (by
          rw [mul_comm ne D]
          exact Nat.mul_le_mul hb Nat.lt_two_pow_self.le)
      let z' := Interpolation.mix z (ind J) (stopTime g U.toFinset z J)
      have hstep : (stateEnc (values k z',(false,[]))).length ≤ B := by
        apply (pending_length k hA hAb hfeas.1 hAg).trans
        exact (Nat.mul_le_mul_left _ (by nlinarith : b+ne+10 ≤ b+ne*(f+1)+10)).trans hB
      have ha : advance pick ((a,graphPack g v k U),B) (values k z,(false,[])) =
          (values k z',(false,[])) := by
        have hh : (stateEnc (values k z',(false,[]))).length ≤ B := hstep
        simp only [advance,guard,hp,h,ite_false,z',hh,ite_true]
      rw [ha]
      have hinc := Finset.card_lt_card (hprogress.resolve_left h)
      have hcard : (low g U.toFinset z').card ≤ U.toFinset.card := Finset.card_filter_le _ _
      have hf' : U.toFinset.card - (low g U.toFinset z').card < f := by
        change (low g U.toFinset z).card < (low g U.toFinset z').card at hinc
        omega
      have hB' : 20*(ne+1)*(b+ne+ne*f+10) ≤ B := by
        convert hB using 2 <;> ring
      obtain ⟨n,Q,hq,he,hn⟩ := ih (b+ne) A hfeas hA hAb hAg hf' hB'
      exact ⟨n+1,Q,hq,.step hdir hmin hlt he,by omega⟩

end Iteration
end PCTSP.RuntimeInterpolation

namespace PCTSP.RuntimeInterpolation
set_option maxHeartbeats 1500000
open Turing.MultiTapeTM WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model DiscountedV6 Growth Interpolation
variable {α V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ} (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (a : α) (U : List (Finset V)) (T : Finset V) (l : E → ℚ) (w : Finset V → ℚ)
variable (pick : Pick α)

/-- The length guard is inactive throughout a valid interpolation run.
The initial vector and fuel alone determine the bound; no external width
or complexity promise is required. -/
theorem solve_spec (rule : PickCorrect g v k a U T l w pick)
    (ht : ∀ C ∈ U.toFinset, Disjoint T C) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (hl : ∀ e, 0 ≤ l e) (z : E → ℚ) (hz : EJ.Feas g T z) :
    ∃ n J, solve pick ((a,graphPack g v k U),values k z) = ([],(true,mask k J)) ∧
      ExactExecution g T l U.toFinset w (TwinStep.clip z) n J ∧
      Join g T J ∧ Minimal g T J ∧
      score g l U.toFinset w J ≤ energy g l U.toFinset w z ∧ n ≤ U.length+1 := by
  let b := (vecEnc (values k z)).length
  let f := U.length+1
  let B := width ((a,graphPack g v k U),values k z)
  have he : Fintype.card E = ne := (Fintype.card_congr k).trans (Fintype.card_fin _)
  obtain ⟨D,hD,hDb,hgrid⟩ := commonDen z (inputBits_length k z)
  have hDb' : D ≤ 2^(ne*b) := by simpa [he,b,mul_comm] using hDb
  have hc : admissible g T (TwinStep.clip z) := TwinStep.clip_admissible hz
  have hgrid' (e : E) : Grid D (TwinStep.clip z e) := by
    unfold TwinStep.clip
    by_cases h : z e ≤ 1
    · simpa only [min_eq_left h] using hgrid e
    · rw [min_eq_right (not_le.mp h).le]
      exact ⟨D,by simp⟩
  have hf : U.toFinset.card - (low g U.toFinset (TwinStep.clip z)).card < f := by
    have := List.toFinset_card_le U
    omega
  have hB : 20*(ne+1)*(ne*b+ne*f+10) ≤ B := by
    have h : B = 100*(ne+1)*(ne*(b+f)+10) := by simp [B,width,b,f]
    rw [h, Nat.mul_add]
    nlinarith
  obtain ⟨n,J,hr,hx,hn⟩ := iterate_spec g v k a U T l w pick rule ht hw B f (ne*b) D hc hD hDb' hgrid' hf hB
  have hrun : solve pick ((a,graphPack g v k U),values k z) = ([],(true,mask k J)) := by
    unfold solve
    have hfuel : fuel ((a,graphPack g v k U),values k z) = f := by simp [fuel,f]
    rw [hfuel, show width ((a,graphPack g v k U),values k z) = B from rfl,
      RuntimeJoinInput.clipped_values]
    exact hr
  obtain ⟨hj,hm,hcost,_⟩ := hx.guarantee ht hw hc
  exact ⟨n,J,hrun,hx,hj,hm,hcost.trans (TwinStep.clip_energy _ _ hl hw),hn⟩

#print axioms PCTSP.RuntimeInterpolation.solve_time
#print axioms PCTSP.RuntimeInterpolation.solve_spec
end PCTSP.RuntimeInterpolation
