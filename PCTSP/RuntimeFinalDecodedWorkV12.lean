module

public import PCTSP.RuntimeStrongCountedSolverV12
public import PCTSP.RuntimeStrongPreprocessV10

@[expose] public section

/-! The final scan, restoration and Euler traversal only receive graph
labels, masks and the merger history. Replay their existing timed
machine on a combinatorial-size tape, with a counted output decoder. -/
namespace PCTSP.RuntimeFinal.Counted
open ExecutableGrowthV8.Counted RuntimeCodecWork
open Turing.MultiTapeTM WTAP.Frontier.Flow WTAP.Frontier.ParityCut Cslib.Encoding
open Finset RuntimeGraphOps
set_option maxHeartbeats 1500000

def unaryW (w : List Bool) : Work ℕ := ⟨w.length,w.length+1⟩

def arcW (w : List Bool) : Work RuntimeEuler.Arc :=
  let a := frameW w
  ⟨(a.val.1.length,a.val.2.length),a.steps+a.val.1.length+a.val.2.length+2⟩

theorem arcW_bound (w : List Bool) : (arcW w).steps ≤ 8*(w.length+1) := by
  have ha := frameW_spec w
  have hb : (frameW w).val.2.length ≤ w.length := by
    rw [ha.1]; exact Cslib.Encoding.length_dropDelimited_le w
  simp only [arcW]
  omega

theorem arcW_enc (a : RuntimeEuler.Arc) : (arcW (RuntimeEuler.arcEnc a)).val = a := by
  change ((frameW (RuntimeEuler.arcEnc a)).val.1.length,
    (frameW (RuntimeEuler.arcEnc a)).val.2.length) = a
  rw [(frameW_spec _).1]
  change ((undelimit (delimit (encUnary a.1)++encUnary a.2)).length,
    (dropDelimited (delimit (encUnary a.1)++encUnary a.2)).length) = a
  simp [undelimit_delimit_append,dropDelimited_delimit_append]

def listW {α : Type} (dec : List Bool → Work α) (w : List Bool) : Work (List α) :=
  if h : w = [] then ⟨[],0⟩ else
    let a := frameW w
    let b := dec a.val.1
    let r := listW dec a.val.2
    ⟨b.val::r.val,a.steps+b.steps+r.steps+2⟩
termination_by w.length
decreasing_by exact frameW_drop_lt h

theorem listW_spec {α : Type} (dec : List Bool → Work α)
    (hdec : ∀ w, (dec w).steps ≤ 8*(w.length+1)) (w : List Bool) :
    (listW dec w).val = (frames w).map (fun b => (dec b).val) ∧
    (listW dec w).steps ≤ 16*(w.length+1)^2 := by
  induction w using listW.induct dec with
  | case1 => rw [listW]; simp
  | case2 w hw a ih =>
    dsimp [a] at ih
    rw [listW,dif_neg hw,frames_of_ne_nil hw]
    simp only
    have ha := frameW_spec w
    have hd := frameW_drop_lt hw
    have hb := hdec (frameW w).val.1
    constructor
    · rw [ih.1,ha.1]; rfl
    · have h1 := ha.2.1
      have h2 := ha.2.2
      have hr := ih.2
      have h4 : 16*((frameW w).val.2.length+1)^2 ≤ 16*w.length^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      calc
        _ ≤ 3*w.length+1+8*(w.length+1)+16*w.length^2+2 := by omega
        _ ≤ 16*(w.length+1)^2 := by nlinarith

theorem listW_enc {α : Type} (dec : List Bool → Work α) (enc : α ↪ List Bool)
    (hdec : ∀ w, (dec w).steps ≤ 8*(w.length+1)) (he : ∀ a, (dec (enc a)).val = a)
    (ls : List α) : (listW dec (encList enc ls)).val = ls := by
  rw [(listW_spec dec hdec _).1,frames_encList,List.map_map]
  simpa only [Function.comp_def,he,List.map_id']

def decodeW (w : List Bool) : Work RuntimeFinal.Output :=
  let a := frameW w
  let k := boolListW a.val.1
  let b := frameW a.val.2
  let ns := listW unaryW b.val.1
  let route := listW arcW b.val.2
  ⟨(k.val,(ns.val,route.val)),a.steps+k.steps+b.steps+ns.steps+route.steps+4⟩

theorem decodeW_enc (z : RuntimeFinal.Output) :
    (decodeW (RuntimeFinal.outputEnc z)).val = z := by
  rcases z with ⟨K,ns,rs⟩
  let tail := RuntimeEuler.multiplicityEnc ns
  have h₁ : (frameW (RuntimeFinal.outputEnc (K,ns,rs))).val =
      (maskEnc K,encProd RuntimeEuler.multiplicityEnc RuntimeEuler.routeEnc (ns,rs)) := by
    rw [(frameW_spec _).1]
    change (undelimit (delimit (maskEnc K)++encProd RuntimeEuler.multiplicityEnc RuntimeEuler.routeEnc (ns,rs)),
      dropDelimited (delimit (maskEnc K)++encProd RuntimeEuler.multiplicityEnc RuntimeEuler.routeEnc (ns,rs))) = _
    rw [undelimit_delimit_append,dropDelimited_delimit_append]
  have h₂ : (frameW (encProd RuntimeEuler.multiplicityEnc RuntimeEuler.routeEnc (ns,rs))).val =
      (RuntimeEuler.multiplicityEnc ns,RuntimeEuler.routeEnc rs) := by
    rw [(frameW_spec _).1]
    change (undelimit (delimit (RuntimeEuler.multiplicityEnc ns)++RuntimeEuler.routeEnc rs),
      dropDelimited (delimit (RuntimeEuler.multiplicityEnc ns)++RuntimeEuler.routeEnc rs)) = _
    rw [undelimit_delimit_append,dropDelimited_delimit_append]
  simp only [decodeW,h₁,h₂]
  rw [(boolListW_spec _).1,frames_encList,List.map_map,
    listW_enc unaryW encUnary (by intro; simp [unaryW]) (by intro; simp [unaryW]),
    listW_enc arcW RuntimeEuler.arcEnc arcW_bound arcW_enc]
  simp [Function.comp_def]

theorem frameW_width (w : List Bool) : (frameW w).val.1.length ≤ w.length ∧
    (frameW w).val.2.length ≤ w.length := by
  refine ⟨(frameW_spec w).2.2,?_⟩
  rw [(frameW_spec w).1]
  exact Cslib.Encoding.length_dropDelimited_le w

theorem decodeW_bound (w : List Bool) : (decodeW w).steps ≤ 64*(w.length+1)^2 := by
  have ha := frameW_spec w
  have hk := boolListW_spec (frameW w).val.1
  have hb := frameW_spec (frameW w).val.2
  have h1 := frameW_width w
  have h2 := frameW_width (frameW w).val.2
  have hn := listW_spec unaryW (by intro; simp [unaryW]) (frameW (frameW w).val.2).val.1
  have hr := listW_spec arcW arcW_bound (frameW (frameW w).val.2).val.2
  have h3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (show (frameW w).val.1.length+1 ≤ w.length+1 by omega) 2)
  have h4 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (show (frameW (frameW w).val.2).val.1.length+1 ≤ w.length+1 by omega) 2)
  have h5 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (show (frameW (frameW w).val.2).val.2.length+1 ≤ w.length+1 by omega) 2)
  simp only [decodeW]
  have ha' := ha.2.1
  have hk' := hk.2
  have hb' := hb.2.1
  have hn' := hn.2
  have hr' := hr.2
  calc
    _ ≤ 3*w.length+1+8*(w.length+1)^2+(3*w.length+1)+16*(w.length+1)^2+16*(w.length+1)^2+4 := by omega
    _ ≤ 64*(w.length+1)^2 := by nlinarith

/-- Counted replay of the actual final-stage executable function
(marked-set formation, backwards scan, pruning, multiplicities and
Euler walk), on arbitrary small graph tapes. -/
theorem exists_finishW :
    ∃ (finishW : RuntimeFinal.Input → ℕ → Work RuntimeFinal.Output) (C e : ℕ),
      ∀ p l, (RuntimeFinal.inputEnc p).length ≤ l →
        (finishW p l).val = RuntimeFinal.finish p ∧
        (finishW p l).steps ≤ C*(l+1)^e+C*(l+1) := by
  obtain ⟨sim,c,d,hs⟩ := RuntimeBoundedMachine.exists_replay RuntimeFinal.finish_time
  let f (p : RuntimeFinal.Input) (l : ℕ) : Work RuntimeFinal.Output :=
    let b := sim p l
    let z := decodeW b.val
    ⟨z.val,16*((RuntimeFinal.inputEnc p).length+1)+b.steps+z.steps⟩
  refine ⟨f,64*(c+1)^2+16+c,2*d,?_⟩
  intro p l hl
  obtain ⟨hv,ht,ho⟩ := hs p l hl
  constructor
  · change (decodeW (sim p l).val).val = RuntimeFinal.finish p
    rw [hv]; exact decodeW_enc _
  · change 16*((RuntimeFinal.inputEnc p).length+1)+(sim p l).steps+(decodeW (sim p l).val).steps ≤ _
    rw [hv]
    have hdec := decodeW_bound (RuntimeFinal.outputEnc (RuntimeFinal.finish p))
    have h1 : (l+1)^d ≤ (l+1)^(2*d) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ (l+1)^d := Nat.succ_le_of_lt (by positivity)
    have h3 : (RuntimeFinal.outputEnc (RuntimeFinal.finish p)).length+1 ≤ (c+1)*(l+1)^d := by nlinarith only [ho,h2]
    have h4 : ((RuntimeFinal.outputEnc (RuntimeFinal.finish p)).length+1)^2 ≤ (c+1)^2*(l+1)^(2*d) := by
      calc
        _ ≤ ((c+1)*(l+1)^d)^2 := Nat.pow_le_pow_left h3 _
        _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm d 2]
    have h5 := Nat.mul_le_mul_left c h1
    have h6 := Nat.mul_le_mul_left 64 h4
    have h7 := Nat.mul_le_mul_left 16 (show (RuntimeFinal.inputEnc p).length+1 ≤ l+1 by omega)
    calc
      _ ≤ 16*(l+1)+(c*(l+1)^(2*d)+c*(l+1))+64*((c+1)^2*(l+1)^(2*d)) := by omega
      _ ≤ _ := by
        rw [show 16*(l+1)+(c*(l+1)^(2*d)+c*(l+1))+64*((c+1)^2*(l+1)^(2*d)) =
          (64*(c+1)^2+c)*(l+1)^(2*d)+(16+c)*(l+1) by ring]
        gcongr <;> omega

#print axioms exists_finishW
end PCTSP.RuntimeFinal.Counted
