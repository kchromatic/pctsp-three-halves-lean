module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeInterpolationV9
public import PCTSP.QuotaCompleteV6
public import PCTSP.MultiPortSizeV6

@[expose] public section

/-! Native variable-threshold line search. The priced cut mask is returned
with the direction; only priced cuts can trigger an intermediate stop.
The memory guard is certified independently of the direction compiler. -/
namespace PCTSP.RuntimeQuotaLoop
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeInterpolation (Vec vecEnc GraphData graphEnc Data dataEnc massAt indicator)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

abbrev StopInput := (RuntimeInterpolation.StopInput × Vec) × Mask
abbrev stopEnc := encProd (encProd RuntimeInterpolation.stopEnc vecEnc) maskEnc

def candidate (p : StopInput) (i : ℕ) : ℚ :=
  let a := massAt p.1.1.1 i
  let b := massAt (p.1.1.1.1,indicator p.1.1.1.1.1.2.length p.1.1.2) i
  let q := p.1.2.getD i 0
  if p.2.getD i false = true ∧ q < a ∧ b < q then (a-q)/(a-b) else 1

def stop (p : StopInput) : ℚ :=
  ((List.range p.1.1.1.1.2.length).map (candidate p)).foldl min 1

theorem candidate_time : ComputableInPolyTime (fun p : StopInput × ℕ => candidate p.1 p.2)
    (encProd stopEnc encUnary) encRat := by
  let p := fst stopEnc encUnary
  let i := snd stopEnc encUnary
  have a := RuntimeInterpolation.massAt_time.comp (p.fst'.fst'.fst'.prod i)
  have m := (length_list edgeEnc).comp p.fst'.fst'.fst'.fst'.fst'.snd'
  have ind := RuntimeInterpolation.indicator_time.comp (m.prod p.fst'.fst'.snd')
  have b := RuntimeInterpolation.massAt_time.comp ((p.fst'.fst'.fst'.fst'.prod ind).prod i)
  have q := listGetDWithInput p.fst'.snd' i (0:ℚ)
  have h := listGetDWithInput p.snd' i false
  let good := bool_and' h (bool_and' (rat_lt' q a) (rat_lt' b q))
  exact (good.ite (rat_div' (rat_sub' a q) (rat_sub' a b)) (const 1)).of_enc_eq
    fun _ => by simp [candidate,Function.comp_def,Bool.and_eq_true]

theorem stop_time : ComputableInPolyTime stop stopEnc encRat := by
  let p := id' (encIn := stopEnc)
  have n := (length_list maskEnc).comp p.fst'.fst'.fst'.fst'.snd'
  exact rat_listMinD.comp ((const 1).prod (listTabulate n candidate_time))

section Loop
variable {α : Type} (aEnc : α ↪ List Bool)
abbrev Params (α : Type) := RuntimeInterpolation.Params (α × Vec)
abbrev paramsEnc := RuntimeInterpolation.paramsEnc (encProd aEnc vecEnc)
abbrev Pick (α : Type) := Params α → Vec → Mask × Mask
abbrev Input (α : Type) := Params α × Vec
abbrev inputEnc := encProd (paramsEnc aEnc) vecEnc
abbrev pickEnc := encProd maskEnc maskEnc

def propose (pick : Pick α) (p : Params α) (s : RuntimeInterpolation.State) : RuntimeInterpolation.State :=
  if s.2.1 then s else
  let J := pick p s.1
  let r := ((p.2,s.1),J.1)
  let t := stop ((r,p.1.2),J.2)
  if t = 1 then ([],(true,J.1)) else (RuntimeInterpolation.mix r t,(false,[]))

def advance (pick : Pick α) (p : Params α × ℕ) (s : RuntimeInterpolation.State) : RuntimeInterpolation.State :=
  RuntimeInterpolation.guard p.2 s (propose pick p.1 s)

def solve (pick : Pick α) (p : Input α) : RuntimeInterpolation.State :=
  ((advance pick (p.1,RuntimeInterpolation.width p))^[RuntimeInterpolation.fuel p])
    (RuntimeJoinInput.clipped p.2,(false,[]))

theorem propose_time {pick : Pick α} (hp : ComputableInPolyTime
    (fun p : Params α × Vec => pick p.1 p.2) (inputEnc aEnc) pickEnc) :
    ComputableInPolyTime (fun p : Params α × RuntimeInterpolation.State => propose pick p.1 p.2)
      (encProd (paramsEnc aEnc) RuntimeInterpolation.stateEnc) RuntimeInterpolation.stateEnc := by
  let p := fst (paramsEnc aEnc) RuntimeInterpolation.stateEnc
  let s := snd (paramsEnc aEnc) RuntimeInterpolation.stateEnc
  have j := hp.comp (p.prod s.fst')
  have r := (p.snd'.prod s.fst').prod j.fst'
  have t := stop_time.comp ((r.prod p.fst'.snd').prod j.snd')
  exact (s.snd'.fst'.ite s ((t.decide_eq' (const 1)).ite
    ((const []).prod ((const true).prod j.fst'))
    ((RuntimeInterpolation.mix_time.comp (r.prod t)).prod (const (false,[]))))).of_enc_eq
    fun _ => by simp [propose,Function.comp_def]

theorem advance_time {pick : Pick α} (hp : ComputableInPolyTime
    (fun p : Params α × Vec => pick p.1 p.2) (inputEnc aEnc) pickEnc) :
    ComputableInPolyTime (fun p : (Params α × ℕ) × RuntimeInterpolation.State => advance pick p.1 p.2)
      (encProd (encProd (paramsEnc aEnc) encUnary) RuntimeInterpolation.stateEnc) RuntimeInterpolation.stateEnc := by
  let p := fst (encProd (paramsEnc aEnc) encUnary) RuntimeInterpolation.stateEnc
  let s := snd (encProd (paramsEnc aEnc) encUnary) RuntimeInterpolation.stateEnc
  exact RuntimeInterpolation.guard_time p.snd' s ((propose_time aEnc hp).comp (p.fst'.prod s))

theorem advance_bound (pick : Pick α) (p : Params α × ℕ) (s : RuntimeInterpolation.State) :
    (RuntimeInterpolation.stateEnc (advance pick p s)).length ≤ (RuntimeInterpolation.stateEnc s).length+p.2 := by
  unfold advance RuntimeInterpolation.guard
  split <;> omega

theorem solve_time {pick : Pick α} (hp : ComputableInPolyTime
    (fun p : Params α × Vec => pick p.1 p.2) (inputEnc aEnc) pickEnc) :
    ComputableInPolyTime (solve pick) (inputEnc aEnc) RuntimeInterpolation.stateEnc := by
  let p := id' (encIn := inputEnc aEnc)
  exact iterateWith_of_bounded_growth (step := advance pick) (p.fst'.prod
      (RuntimeInterpolation.width_time (encProd aEnc vecEnc)))
    (RuntimeInterpolation.fuel_time (encProd aEnc vecEnc))
    ((RuntimeJoinInput.clipped_time.comp p.snd').prod (const (false,[])))
    (advance_time aEnc hp) (RuntimeInterpolation.width_time (encProd aEnc vecEnc)).polyBounded
    (fun _ _ => advance_bound _ _ _)

end Loop
end PCTSP.RuntimeQuotaLoop

namespace PCTSP.RuntimeQuotaLoop
open Turing.MultiTapeTM WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model Interpolation Growth
open RuntimeInterpolation (Vec vecEnc  values graphPack)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

section Stop
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) {nv ne : ℕ} (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (U : List (Finset V)) (q : Finset V → ℕ)
variable (z : E → ℚ) (J : Finset E) (H : Finset (Finset V))
local notation "cap" => (fun C => (q C : ℚ))
local notation "p" => (((graphPack g v k U,values k z),mask k J),U.map cap)
local notation "packed" => (p,U.map (fun C => decide (C ∈ H)))

def times : Finset ℚ :=
  insert 1 (((U.toFinset ∩ H).filter (fun C => cap C < mass z (g.cut C) ∧ mass (ind J) (g.cut C) < cap C)).image
      (fun C => (mass z (g.cut C)-cap C)/(mass z (g.cut C)-mass (ind J) (g.cut C))))

def stopTime : ℚ := (times g U q z J H).min' ⟨1,mem_insert_self _ _⟩

theorem candidate_spec (i : Fin U.length) :
    candidate packed i.val = if U[i.val] ∈ H ∧ cap U[i.val] < mass z (g.cut U[i.val]) ∧
        mass (ind J) (g.cut U[i.val]) < cap U[i.val]
      then (mass z (g.cut U[i.val])-cap U[i.val])/(mass z (g.cut U[i.val])-mass (ind J) (g.cut U[i.val])) else 1 := by
  unfold candidate
  simp only [RuntimeInterpolation.graphPack_m,RuntimeInterpolation.indicator_spec,RuntimeInterpolation.massAt_spec g v k U z i,
    RuntimeInterpolation.massAt_spec g v k U (ind J) i]
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_map]
  simp

private theorem fold_min_le (xs : List ℚ) (a : ℚ) : xs.foldl min a ≤ a ∧ ∀ x ∈ xs, xs.foldl min a ≤ x := by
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

theorem stopTime_le_one : stopTime g U q z J H ≤ 1 :=
  Finset.min'_le _ _ (mem_insert_self _ _)

theorem stop_spec : stop packed = stopTime g U q z J H := by
  let xs := (List.range U.length).map (candidate packed)
  have raw : stop packed = xs.foldl min 1 := by simp [stop,xs]
  rw [raw]
  obtain ⟨ha,hx⟩ := fold_min_le xs 1
  apply le_antisymm
  · apply Finset.le_min'
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ha
    · obtain ⟨C,hC,rfl⟩ := mem_image.mp ht
      obtain ⟨hC,hCz,hCJ⟩ := mem_filter.mp hC
      obtain ⟨hu,hh⟩ := mem_inter.mp hC
      obtain ⟨i,hi,hie⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
      have hm : candidate packed i ∈ xs :=
        List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
      have hh' := hx _ hm
      rw [candidate_spec g v k U q z J H ⟨i,hi⟩,hie,if_pos ⟨hh,hCz,hCJ⟩] at hh'
      exact hh'
  · apply le_fold_min xs 1 _ (stopTime_le_one g U q z J H)
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    have hi' := List.mem_range.mp hi
    rw [candidate_spec g v k U q z J H ⟨i,hi'⟩]
    split
    · rename_i h
      exact Finset.min'_le _ _ (mem_insert_of_mem (mem_image.mpr
        ⟨U[i],mem_filter.mpr ⟨mem_inter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hi'),h.1⟩,h.2⟩,rfl⟩))
    · exact stopTime_le_one g U q z J H

theorem stopTime_pos : 0 < stopTime g U q z J H := by
  have hh : stopTime g U q z J H ∈ times g U q z J H := Finset.min'_mem _ _
  rcases mem_insert.mp hh with h|h
  · rw [h]; norm_num
  · obtain ⟨C,hC,he⟩ := mem_image.mp h
    obtain ⟨_,hi,hlo⟩ := mem_filter.mp hC
    rw [← he]
    exact div_pos (sub_pos.mpr hi) (sub_pos.mpr (hlo.trans hi))

theorem stopTime_event (ht : stopTime g U q z J H < 1) :
    ∃ C ∈ H, cap C < mass z (g.cut C) ∧ mass (ind J) (g.cut C) < cap C ∧
      mass (mix z (ind J) (stopTime g U q z J H)) (g.cut C) = cap C := by
  have hh : stopTime g U q z J H ∈ times g U q z J H := Finset.min'_mem _ _
  obtain ⟨C,hm,he⟩ := mem_image.mp ((mem_insert.mp hh).resolve_left ht.ne)
  obtain ⟨hC,hi,hlo⟩ := mem_filter.mp hm
  refine ⟨C,(mem_inter.mp hC).2,hi,hlo,?_⟩
  rw [← he,mass_mix]
  have hdiv := div_mul_cancel₀ (mass z (g.cut C) - cap C)
    (ne_of_gt (sub_pos.mpr (hlo.trans hi)))
  linarith only [hdiv]

variable {T : Finset V} {l : E → ℚ} {w : Finset V → ℚ}

theorem stopTime_guarantee (dir : Quota.direction g T l U.toFinset H w cap z J)
    (hz : admissible g T z) (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) :
    let t := stopTime g U q z J H
    0 < t ∧ t ≤ 1 ∧ admissible g T (mix z (ind J) t) ∧
      Quota.energy g l U.toFinset w cap (mix z (ind J) t) ≤ Quota.energy g l U.toFinset w cap z ∧
      (t = 1 ∨ Quota.low g U.toFinset cap z ⊂ Quota.low g U.toFinset cap (mix z (ind J) t)) := by
  obtain ⟨hj,hu,onC,offC,cheap⟩ := dir
  have hp := stopTime_pos g U q z J H
  have hl := stopTime_le_one g U q z J H
  have safe : ∀ C ∈ H, cap C ≤ mass (mix z (ind J) (stopTime g U q z J H)) (g.cut C) := by
    intro C hc
    by_cases h : mass (ind J) (g.cut C) < cap C
    · apply (Quota.boundary_iff (onC _ hc) h).mpr
      exact Finset.min'_le _ _ (mem_insert_of_mem (mem_image.mpr
        ⟨C,mem_filter.mpr ⟨mem_inter.mpr ⟨hu hc,hc⟩,onC C hc,h⟩,rfl⟩))
    · rw [mass_mix]
      linarith only [mul_le_mul_of_nonneg_left (onC C hc).le (sub_nonneg.mpr hl),
        mul_le_mul_of_nonneg_left (not_lt.mp h) hp.le]
  refine ⟨hp,hl, admissible_mix hz (admissible_ind hj) hp.le hl,
    Quota.descent hu hw onC offC cheap hp.le hl safe,?_⟩
  rcases hl.eq_or_lt with he|hl'
  · exact .inl he
  · obtain ⟨C,hC,hi,_,hbind⟩ := stopTime_event g U q z J H hl'
    refine .inr ⟨Quota.low_mono onC offC hp.le hl,?_⟩
    intro hsub
    have hm : C ∈ Quota.low g U.toFinset cap (mix z (ind J) (stopTime g U q z J H)) :=
      mem_filter.mpr ⟨hu hC,hbind.le⟩
    exact (not_le_of_gt hi) (mem_filter.mp (hsub hm)).2
end Stop
end PCTSP.RuntimeQuotaLoop

namespace PCTSP.RuntimeQuotaLoop
open Turing.MultiTapeTM WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model Interpolation Growth
open RuntimeInterpolation (Vec vecEnc  values graphPack)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

section Iteration
variable {α V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ} (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (a : α) (U : List (Finset V)) (T : Finset V) (l : E → ℚ) (w : Finset V → ℚ)
variable (q : Finset V → ℕ) (pick : Pick α)
local notation "cap" => (fun C => (q C : ℚ))
local notation "p" => ((a,U.map cap),graphPack g v k U)

def PickCorrect : Prop :=
  ∀ z, admissible g T z → ∃ H J,
    pick p (values k z) = (mask k J,U.map fun C => decide (C ∈ H)) ∧
    Quota.direction g T l U.toFinset H w cap z J ∧ Minimal g T J

theorem iterate_spec (rule : PickCorrect g v k a U T l w q pick)
    (hw : ∀ C ∈ U.toFinset, 0 ≤ w C)
    (B f b D : ℕ) {z : E → ℚ} (hz : admissible g T z)
    (hd : 0 < D) (hb : D ≤ 2^b) (hg : ∀ e, Grid D (z e))
    (hf : U.toFinset.card - (Quota.low g U.toFinset cap z).card < f)
    (hB : 20*(ne+1)*(b+ne*f+10) ≤ B) :
    ∃ n J, ((advance pick (p,B))^[f]) (values k z,(false,[])) =
      ([],(true,mask k J)) ∧ Quota.Execution g T l U.toFinset w cap z n J ∧
      Minimal g T J ∧ n ≤ f := by
  induction f generalizing z b D with
  | zero => omega
  | succ f ih =>
    obtain ⟨H,J,hpick,hdir,hmin⟩ := rule z hz
    obtain ⟨hpos,hstop,hfeas,hcost,hprogress⟩ := stopTime_guarantee g U q z J H hdir hz hw
    rw [Function.iterate_succ_apply]
    let t := stopTime g U q z J H
    have hp : propose pick p (values k z,(false,[])) =
        if t = 1 then ([],(true,mask k J)) else
          (values k (Interpolation.mix z (ind J) t),(false,[])) := by
      simp only [propose,Bool.false_eq_true,ite_false,hpick,stop_spec g v k U q z J H,
        RuntimeInterpolation.mix_spec, t]
    by_cases h : t = 1
    · have hdone : (RuntimeInterpolation.stateEnc ([],(true,mask k J))).length ≤ B := by
        apply (RuntimeInterpolation.finished_length k J b).trans
        exact (Nat.mul_le_mul_left _ (by omega : b+10 ≤ b+ne*(f+1)+10)).trans hB
      have ha : advance pick (p,B) (values k z,(false,[])) = ([],(true,mask k J)) := by
        simp only [advance,RuntimeInterpolation.guard,hp,h,ite_true,hdone]
      have hfix : advance pick (p,B) ([],(true,mask k J)) =
          ([],(true,mask k J)) := by simp [advance,RuntimeInterpolation.guard,propose]
      rw [ha,Function.iterate_fixed hfix]
      change Quota.energy g l U.toFinset w cap (mix z (ind J) t) ≤ _ at hcost
      rw [h] at hcost
      have hmix : mix z (ind J) 1 = ind J := by ext; simp [mix]
      rw [hmix] at hcost
      exact ⟨1,J,rfl,.finish hdir hcost,hmin,by omega⟩
    · have hlt : t < 1 := lt_of_le_of_ne hstop h
      obtain ⟨C,hC,hzi,hlo,he⟩ := stopTime_event g U q z J H hlt
      obtain ⟨A,hA,hAB,hAg⟩ := Quota.denominator hd hz hg hzi hlo he
      have hm : Fintype.card E = ne := (Fintype.card_congr k).trans (Fintype.card_fin _)
      have hAb : A ≤ 2^(b+ne) := by
        rw [hm] at hAB
        rw [pow_add]
        exact hAB.trans (by
          rw [mul_comm ne D]
          exact Nat.mul_le_mul hb Nat.lt_two_pow_self.le)
      let z' := Interpolation.mix z (ind J) t
      have hstep : (RuntimeInterpolation.stateEnc (values k z',(false,[]))).length ≤ B := by
        apply (RuntimeInterpolation.pending_length k hA hAb hfeas.1 hAg).trans
        exact (Nat.mul_le_mul_left _ (by nlinarith : b+ne+10 ≤ b+ne*(f+1)+10)).trans hB
      have ha : advance pick (p,B) (values k z,(false,[])) =
          (values k z',(false,[])) := by
        have hh : (RuntimeInterpolation.stateEnc (values k z',(false,[]))).length ≤ B := hstep
        simp only [advance,RuntimeInterpolation.guard,hp,h,ite_false,z',hh,ite_true]
      rw [ha]
      have hprog := hprogress.resolve_left h
      have hinc := Finset.card_lt_card hprog
      have hcard : (Quota.low g U.toFinset cap z').card ≤ U.toFinset.card := Finset.card_filter_le _ _
      have hf' : U.toFinset.card - (Quota.low g U.toFinset cap z').card < f := by
        change (Quota.low g U.toFinset cap z).card < (Quota.low g U.toFinset cap z').card at hinc
        omega
      have hB' : 20*(ne+1)*(b+ne+ne*f+10) ≤ B := by
        convert hB using 2 <;> ring
      obtain ⟨n,Q,hq,ex,hm,hn⟩ := ih (b+ne) A hfeas hA hAb hAg hf' hB'
      exact ⟨n+1,Q,hq,.step hdir ⟨hpos,hlt⟩ ⟨C,hC,hlo,he⟩ hfeas hprog hcost ex,hm,by omega⟩

/-- Valid interpolation does not reject a candidate for size: the
common denominator has growth at most m per proper step, regardless
of the value of the independent integer cap of that step. -/
theorem solve_spec (rule : PickCorrect g v k a U T l w q pick)
    (hw : ∀ C ∈ U.toFinset, 0 ≤ w C) (hl : ∀ e, 0 ≤ l e)
    (z : E → ℚ) (hz : EJ.Feas g T z) :
    ∃ n J, solve pick (p,values k z) = ([],(true,mask k J)) ∧
      Quota.Execution g T l U.toFinset w cap (TwinStep.clip z) n J ∧
      Join g T J ∧ Minimal g T J ∧
      Quota.energy g l U.toFinset w cap (ind J) ≤ Quota.energy g l U.toFinset w cap z ∧ n ≤ U.length+1 := by
  let b := (vecEnc (values k z)).length
  let f := U.length+1
  let B := RuntimeInterpolation.width (p,values k z)
  have he : Fintype.card E = ne := (Fintype.card_congr k).trans (Fintype.card_fin _)
  obtain ⟨D,hD,hDb,hgrid⟩ := commonDen z (RuntimeInterpolation.inputBits_length k z)
  have hDb' : D ≤ 2^(ne*b) := by simpa [he,b,mul_comm] using hDb
  have hc : admissible g T (TwinStep.clip z) := TwinStep.clip_admissible hz
  have hgrid' (e : E) : Grid D (TwinStep.clip z e) := by
    unfold TwinStep.clip
    by_cases h : z e ≤ 1
    · simpa only [min_eq_left h] using hgrid e
    · rw [min_eq_right (not_le.mp h).le]
      exact ⟨D,by simp⟩
  have hf : U.toFinset.card - (Quota.low g U.toFinset cap (TwinStep.clip z)).card < f := by
    have := List.toFinset_card_le U
    omega
  have hB : 20*(ne+1)*(ne*b+ne*f+10) ≤ B := by
    have h : B = 100*(ne+1)*(ne*(b+f)+10) := by simp [B,RuntimeInterpolation.width,b,f]
    rw [h, Nat.mul_add]
    nlinarith
  obtain ⟨n,J,hr,hx,hm,hn⟩ := iterate_spec g v k a U T l w q pick rule hw B f (ne*b) D hc hD hDb' hgrid' hf hB
  have hrun : solve pick (p,values k z) = ([],(true,mask k J)) := by
    unfold solve
    have hfuel : RuntimeInterpolation.fuel (p,values k z) = f := by simp [RuntimeInterpolation.fuel,f]
    rw [hfuel, show RuntimeInterpolation.width (p,values k z) = B from rfl,RuntimeJoinInput.clipped_values]
    exact hr
  obtain ⟨hj,hcost,_⟩ := hx.guarantee
  exact ⟨n,J,hrun,hx,hj,hm,hcost.trans (Quota.energy_mono hl hw (fun e => min_le_left _ _)),hn⟩
end Iteration

#print axioms solve_time
#print axioms solve_spec
end PCTSP.RuntimeQuotaLoop
