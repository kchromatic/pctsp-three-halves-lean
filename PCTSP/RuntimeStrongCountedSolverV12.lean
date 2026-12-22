module

public import PCTSP.FrankTardosIntermediateV12
public import PCTSP.RuntimeCodecWorkV12

@[expose] public section

/-! Composition of the counted native weight reduction with the bounded
bit-machine optimizer. Only compressed graph/weight tapes are passed to
the replay, never the unbounded original weights. -/
namespace PCTSP.RuntimeStrong
open Turing.MultiTapeTM WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open ExecutableGrowthV8.Counted FrankTardos Cslib.Encoding RuntimeCodecWork
open Finset Model RuntimeGraphOps
set_option maxHeartbeats 1500000

def decodeResultW (w : List Bool) : Work Result :=
  let a := frameW w
  let b := boolListW a.val.2
  ⟨(a.val.1.headD false,b.val),a.steps+b.steps+2⟩

theorem decodeResultW_spec (w : List Bool) :
    (decodeResultW w).val =
      ((undelimit w).headD false,(frames (dropDelimited w)).map (fun b => b.headD false)) ∧
    (decodeResultW w).steps ≤ 16*(w.length+1)^2 := by
  have ha := frameW_spec w
  have hb := boolListW_spec (frameW w).val.2
  constructor
  · change ((frameW w).val.1.headD false,(boolListW (frameW w).val.2).val) = _
    rw [hb.1,ha.1]
  · have h1 := ha.2.1
    have h2 : (frameW w).val.2.length ≤ w.length := by
      rw [ha.1]
      exact Cslib.Encoding.length_dropDelimited_le w
    have h3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (show (frameW w).val.2.length+1 ≤ w.length+1 by omega) 2)
    simp only [decodeResultW]
    have h4 := hb.2
    calc
      _ ≤ 3*w.length+1+8*(w.length+1)^2+2 := by omega
      _ ≤ 16*(w.length+1)^2 := by nlinarith

theorem decodeResultW_enc (z : Result) : (decodeResultW (resultEnc z)).val = z := by
  rcases z with ⟨b,bs⟩
  rw [(decodeResultW_spec _).1]
  change ((undelimit (delimit (encBool b)++maskEnc bs)).headD false,
    (frames (dropDelimited (delimit (encBool b)++maskEnc bs))).map _) = (b,bs)
  simp only [undelimit_delimit_append,dropDelimited_delimit_append,frames_encList,List.map_map,Function.comp_def]
  change (b, bs.map (fun x => ([x] : List Bool).headD false)) = (b,bs)
  simp

/-- Counted optimizer on an explicitly bounded input tape. The linear
encoder charge reads and emits binary digits (including framed
integers/rationals) and labels, while the decoder charges actual
frame and Boolean list scans. -/
theorem exists_countedSolve {solve : Params → Result}
    (hS : ComputableInPolyTime solve paramsEnc resultEnc) :
    ∃ (solveW : Params → ℕ → Work Result) (C e : ℕ),
      ∀ p l, (paramsEnc p).length ≤ l →
        (solveW p l).val = solve p ∧
        (solveW p l).steps ≤ C*(l+1)^e+C*(l+1) := by
  obtain ⟨sim,c,d,hs⟩ := RuntimeBoundedMachine.exists_replay hS
  let f (p : Params) (l : ℕ) : Work Result :=
    let b := sim p l
    let z := decodeResultW b.val
    ⟨z.val,16*((paramsEnc p).length+1)+b.steps+z.steps⟩
  refine ⟨f,16*(c+1)^2+16+c,2*d,?_⟩
  intro p l hl
  obtain ⟨hv,ht,ho⟩ := hs p l hl
  constructor
  · change (decodeResultW (sim p l).val).val = solve p
    rw [hv]
    exact decodeResultW_enc _
  · change 16*((paramsEnc p).length+1)+(sim p l).steps+(decodeResultW (sim p l).val).steps ≤ _
    rw [hv]
    have hdec := (decodeResultW_spec (resultEnc (solve p))).2
    have h1 : (l+1)^d ≤ (l+1)^(2*d) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ (l+1)^d := Nat.succ_le_of_lt (by positivity)
    have h3 : (resultEnc (solve p)).length+1 ≤ (c+1)*(l+1)^d := by nlinarith only [ho,h2]
    have h4 : (((resultEnc (solve p)).length+1)^2) ≤ (c+1)^2*(l+1)^(2*d) := by
      calc
        _ ≤ ((c+1)*(l+1)^d)^2 := Nat.pow_le_pow_left h3 _
        _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm d 2]
    have h5 := Nat.mul_le_mul_left c h1
    have h6 := Nat.mul_le_mul_left 16 h4
    have h7 := Nat.mul_le_mul_left 16 (show (paramsEnc p).length+1 ≤ l+1 by omega)
    calc
      _ ≤ 16*(l+1)+(c*(l+1)^(2*d)+c*(l+1))+16*((c+1)^2*(l+1)^(2*d)) := by omega
      _ ≤ _ := by
        rw [show 16*(l+1)+(c*(l+1)^(2*d)+c*(l+1))+16*((c+1)^2*(l+1)^(2*d)) =
          (16*(c+1)^2+c)*(l+1)^(2*d)+(16+c)*(l+1) by ring]
        gcongr <;> omega

def reduceCap (C e m s : ℕ) : ℕ :=
  let d := m+s
  let N := d*(m+1)+1
  d*(stepCap C e d N)+5*d+2+4*(d+1)

theorem stepCap_mono (C e : ℕ) {d N d' N' : ℕ} (hd : d ≤ d') (hN : N ≤ N') :
    stepCap C e d N ≤ stepCap C e d' N' := by
  unfold stepCap gridInputCap gridWidth
  gcongr

theorem reduceCap_mono (C e m : ℕ) {s t : ℕ} (h : s ≤ t) :
    reduceCap C e m s ≤ reduceCap C e m t := by
  unfold reduceCap
  dsimp only
  gcongr
  exact stepCap_mono C e (by omega) (by gcongr)

def solveCap (C e n m s : ℕ) : ℕ := C*(bound n m s+1)^e+C*(bound n m s+1)

theorem solveCap_mono (C e n m : ℕ) {s t : ℕ} (h : s ≤ t) :
    solveCap C e n m s ≤ solveCap C e n m t := by
  unfold solveCap
  have := bound_mono n m h
  gcongr

def runCap (C e K f n m s : ℕ) := reduceCap C e m s + solveCap K f n m s + 3

/-- Composition on arbitrary valid bounded compressed tapes. The
first bound depends only on the list dimensions; the second bound
is guaranteed by reduce_small on every typed packed instance. -/
theorem exists_countedRun {solve : Params → Result}
    (hS : ComputableInPolyTime solve paramsEnc resultEnc) :
    ∃ (runW : Params → Work Result) (C e K f : ℕ),
      ∀ p, (weights p).1.length = m p → (weights p).2.length = s p →
        (paramsEnc (replaceWeights p (reduce nativeCompress p))).length ≤ budget p →
        (runW p).val = run (reduce nativeCompress) solve p ∧
        (runW p).steps ≤ runCap C e K f (n p) (m p) (s p) := by
  obtain ⟨reduceW,C,e,hval,hcap⟩ := FrankTardos.exists_countedReduce
  obtain ⟨solveW,K,f,hsolve⟩ := exists_countedSolve hS
  let runW (p : Params) : Work Result :=
    let a := reduceW p
    let q := replaceWeights p a.val
    let b := solveW q (budget p)
    ⟨b.val,a.steps+b.steps+3⟩
  refine ⟨runW,C,e,K,f,?_⟩
  intro p h₁ h₂ hb
  have hr := hcap p h₁ h₂
  have hs := hsolve (replaceWeights p (reduce nativeCompress p)) (budget p) hb
  simp only [runW,hval,runCap,run,hs.1]
  constructor
  · trivial
  · change (reduceW p).steps+(solveW (replaceWeights p (reduce nativeCompress p)) (budget p)).steps+3 ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add hr hs.2) 3

/-- Graph-size bound (merger family has at most 2n sets), for the same
compressed executable optimizer. -/
theorem exists_countedRun_packed {solve : Params → Result}
    (hS : ComputableInPolyTime solve paramsEnc resultEnc) :
    ∃ (runW : Params → Work Result) (C e K f : ℕ),
      ∀ (V E : Type) [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
        (nv ne : ℕ) (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
        {R : Finset V} (fr : Growth.Forest g R) (T : Finset V)
        (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ),
        regions.Nodup → regions.toFinset ⊆ fr.fam →
        let p := RuntimeDirection.pack g v k T fr.D regions l w
        (runW p).val = run (reduce nativeCompress) solve p ∧
        (runW p).steps ≤ runCap C e K f nv ne (2*nv) := by
  obtain ⟨runW,C,e,K,f,hRun⟩ := exists_countedRun hS
  refine ⟨runW,C,e,K,f,?_⟩
  intro V E _ _ _ _ nv ne g v k R fr T regions l w hr hf p
  have h₁ : (weights p).1.length = m p := by
    change (weights (RuntimeDirection.pack g v k T fr.D regions l w)).1.length = _
    rw [weights_pack,m_pack]
    simp
  have h₂ : (weights p).2.length = s p := by
    change (weights (RuntimeDirection.pack g v k T fr.D regions l w)).2.length = _
    rw [weights_pack,s_pack]
    simp
  have hb := reduce_small g v k T fr.D regions l w nativeCompress_correct hr
  have hc := region_bound g regions fr v hr hf
  have h := hRun p h₁ h₂ hb
  refine ⟨h.1,h.2.trans ?_⟩
  change runCap C e K f (n p) (m p) (s p) ≤ _
  rw [n_pack,m_pack,s_pack]
  unfold runCap
  have hred := reduceCap_mono C e ne hc
  have hsol := solveCap_mono K f nv ne hc
  omega

#print axioms exists_countedRun
#print axioms exists_countedRun_packed
end PCTSP.RuntimeStrong
