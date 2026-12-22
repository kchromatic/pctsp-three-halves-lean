module

public import PCTSP.RuntimeRationalFeasGrowthV12

@[expose] public section

/-! Timed bounded feasibility iteration with arbitrary timed separating oracles.
An all-zero separating row stands for an explicit emptiness certificate. -/
namespace PCTSP.RuntimeRationalFeasV12
open Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1500000

abbrev LoopState := Option Bool × State
abbrev loopStateEnc := encProd (encOption encBool) stateEnc

def initial (m : ℕ) : LoopState := (none,rawInitial m)
def advance {α : Type} (sep : α × Point → Option RawVec) (par : ℕ × α)
    (s : LoopState) : LoopState :=
  if s.1.isSome then s else
  match sep (par.2,s.2.1) with
  | none => (some true,s.2)
  | some h => if FrankTardos.rawNorm h = 0 then (some false,s.2)
              else (none,rawStep par.1 h s.2)
def loop {α : Type} (sep : α × Point → Option RawVec) (m fuel : ℕ) (p : α) : LoopState :=
  (advance sep (m,p))^[fuel] (initial m)
def run {α : Type} (sep : α × Point → Option RawVec) (m fuel : ℕ) (p : α) : Option Point :=
  let s := loop sep m fuel p
  if s.1 = some true then some s.2.1 else none

theorem initial_time : ComputableInPolyTime initial encUnary loopStateEnc :=
  (const (encOut := encOption encBool) none).prod rawInitial_time

theorem advance_time {α : Type} {a : α ↪ List Bool} {sep : α × Point → Option RawVec}
    (ht : ComputableInPolyTime sep (encProd a pointEnc) (encOption vecEnc)) :
    ComputableInPolyTime (fun x : (ℕ × α) × LoopState => advance sep x.1 x.2)
      (encProd (encProd encUnary a) loopStateEnc) loopStateEnc := by
  let x := id' (encIn := encProd (encProd encUnary a) loopStateEnc)
  let t := ht.comp (x.fst'.snd'.prod x.snd'.snd'.fst')
  let h := optionGetDWithInput t (const [])
  let z := FrankTardos.rawNorm_time.comp h
  let r := rawStep_time.comp (x.fst'.fst'.prod (h.prod x.snd'.snd'))
  have g := ((optionIsSome t).ite ((z.decide_eq' (const 0)).ite_decide
    ((const (encOut := encOption encBool) (some false)).prod x.snd'.snd') ((const (encOut := encOption encBool) none).prod r))
    ((const (encOut := encOption encBool) (some true)).prod x.snd'.snd'))
  refine ((optionIsSome x.snd'.fst').ite x.snd' g).of_enc_eq ?_
  intro v
  rcases v with ⟨⟨m,p⟩,s⟩
  cases hs : s.1 <;> cases ht' : sep (p,s.2.1) <;> simp [advance,hs,ht']

theorem Bounded.mono {R T : ℕ} {s : State} (h : Bounded R s) (hRT : R ≤ T) : Bounded T s :=
  ⟨h.1.trans hRT,fun i => (h.2.1 i).trans hRT, fun i j => (h.2.2 i j).trans hRT⟩

theorem advance_sized {α : Type} (sep : α × Point → Option RawVec) (m : ℕ) (p : α)
    {s : LoopState} (hs : Sized m s.2) : Sized m (advance sep (m,p) s).2 := by
  unfold advance
  split
  · exact hs
  · split
    · exact hs
    · split
      · exact hs
      · exact rawStep_sized _ _ _

theorem advance_wf {α : Type} (sep : α × Point → Option RawVec) {m : ℕ} (hm : 0 < m)
    (p : α) {s : LoopState} (hs : WellFormed m s.2) : WellFormed m (advance sep (m,p) s).2 := by
  unfold advance
  split
  · exact hs
  · split
    · exact hs
    · split
      · exact hs
      · exact rawStep_wf hm _ hs

theorem advance_bound {α : Type} (sep : α × Point → Option RawVec) (m : ℕ) (p : α)
    {s : LoopState} {R : ℕ} (hs : Bounded R s.2) : Bounded (K m*R) (advance sep (m,p) s).2 := by
  have hh : Bounded (K m*R) s.2 := hs.mono (by
    simpa using Nat.mul_le_mul_right R (K_pos m))
  unfold advance
  split
  · exact hh
  · split
    · exact hh
    · split
      · exact hh
      · exact rawStep_bound _ _ hs

theorem loop_sized {α : Type} (sep : α × Point → Option RawVec) (m k : ℕ) (p : α) :
    Sized m (loop sep m k p).2 := by
  induction k with
  | zero => exact rawInitial_sized _
  | succ k ih =>
    rw [loop,Function.iterate_succ_apply']
    exact advance_sized _ _ _ ih

theorem loop_wf {α : Type} (sep : α × Point → Option RawVec) {m : ℕ} (hm : 0 < m)
    (k : ℕ) (p : α) : WellFormed m (loop sep m k p).2 := by
  induction k with
  | zero => exact rawInitial_wf _
  | succ k ih =>
    rw [loop,Function.iterate_succ_apply']
    exact advance_wf _ hm _ ih

theorem loop_bound {α : Type} (sep : α × Point → Option RawVec) (m k : ℕ) (p : α) :
    Bounded ((2*m+1)*K m^k) (loop sep m k p).2 := by
  induction k with
  | zero => simpa [loop,initial] using rawInitial_bound m
  | succ k ih =>
    rw [loop,Function.iterate_succ_apply',pow_succ]
    have h := advance_bound sep m p ih
    convert h using 1 <;> first | ring | rfl

def cap (m fuel : ℕ) : ℕ := 5 + stateBits m (width m fuel)

theorem loop_bits {α : Type} (sep : α × Point → Option RawVec) (m fuel k : ℕ) (hk : k ≤ fuel)
    (p : α) : (loopStateEnc (loop sep m k p)).length ≤ cap m fuel := by
  have hwidth : width m k ≤ width m fuel := by
    unfold width
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
  have hb : Bounded (2^(width m fuel)) (loop sep m k p).2 :=
    (loop_bound sep m k p).mono ((width_bound m k).trans (Nat.pow_le_pow_right (by decide) hwidth))
  have hs := state_bits (loop_sized sep m k p) hb
  have ho : (encOption encBool (loop sep m k p).1).length ≤ 2 := by
    cases (loop sep m k p).1 with
    | none => decide
    | some b => cases b <;> decide
  rw [loopStateEnc,length_encProd,cap]
  omega

abbrev runInputEnc {α : Type} (a : α ↪ List Bool) :=
  encProd (encProd encUnary encUnary) a

theorem cap_poly {α : Type} (a : α ↪ List Bool) :
    PolyBounded (fun x : (ℕ × ℕ) × α => (runInputEnc a x).length)
      (fun x => cap x.1.1 x.1.2) := by
  let x := id' (encIn := runInputEnc a)
  have hm : PolyBounded (fun z => (runInputEnc a z).length) (fun z => z.1.1) := by
    simpa [encUnary_apply] using x.fst'.fst'.polyBounded_length
  have hk : PolyBounded (fun z => (runInputEnc a z).length) (fun z => z.1.2) := by
    simpa [encUnary_apply] using x.fst'.snd'.polyBounded_length
  have h1 := (binary_add' (binary_mul' (const 2) (unary_to_binary.comp x.fst'.fst')) (const 1)).polyBounded_length
  have h2 := (K_time.comp x.fst'.fst').polyBounded_length
  have hw : PolyBounded (fun z => (runInputEnc a z).length) (fun z => width z.1.1 z.1.2) :=
    h1.add (hk.mul h2)
  have hv : PolyBounded (fun z => (runInputEnc a z).length) (fun z => vecBits z.1.1 (width z.1.1 z.1.2)) :=
    hm.mul (((PolyBounded.const 2).mul (hw.add (.const 2))).add (.const 1))
  have hp : PolyBounded (fun z => (runInputEnc a z).length) (fun z => matBits z.1.1 (width z.1.1 z.1.2)) :=
    hm.mul (((PolyBounded.const 2).mul hv).add (.const 1))
  exact (PolyBounded.const 5).add ((((PolyBounded.const 2).mul
    (((((PolyBounded.const 2).mul (hw.add (.const 1))).add (.const 1))).add hv)).add (.const 1)).add hp)

theorem loop_time {α : Type} (a : α ↪ List Bool) {sep : α × Point → Option RawVec}
    (ht : ComputableInPolyTime sep (encProd a pointEnc) (encOption vecEnc)) :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × α => loop sep x.1.1 x.1.2 x.2)
      (runInputEnc a) loopStateEnc := by
  let x := id' (encIn := runInputEnc a)
  exact iterateWith (step := advance sep) (x.fst'.fst'.prod x.snd') x.fst'.snd'
    (initial_time.comp x.fst'.fst') (advance_time ht) (cap_poly a)
    (fun z k hk => loop_bits sep z.1.1 z.1.2 k hk z.2)

theorem run_time {α : Type} (a : α ↪ List Bool) {sep : α × Point → Option RawVec}
    (ht : ComputableInPolyTime sep (encProd a pointEnc) (encOption vecEnc)) :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × α => run sep x.1.1 x.1.2 x.2)
      (runInputEnc a) (encOption pointEnc) :=
  let t := loop_time a ht
  (t.fst'.decide_eq' (const (some true))).ite_decide
    ((optionSome pointEnc).comp t.snd'.fst') (const none)

#print axioms rawStep_time
#print axioms run_time

end PCTSP.RuntimeRationalFeasV12
