module

public import PCTSP.RuntimeBoundedMachineV12
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode

@[expose] public section

/-! Primitive counted decoders used by bounded-tape simulations. Each
binary digit is reconstructed using one doubling and addition. Each
frame is read once by a paired prefix/suffix scan. -/
namespace PCTSP.RuntimeCodecWork
open Turing.MultiTapeTM Cslib.Encoding ExecutableGrowthV8.Counted

def bitsW : List Bool → Work ℕ
  | [] => ⟨0,0⟩
  | b::w =>
    let z := bitsW w
    ⟨Nat.bit b z.val,z.steps+3⟩

theorem bitsW_spec (w : List Bool) :
    (bitsW w).val = Decoder.nat.decode w ∧ (bitsW w).steps = 3*w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    constructor
    · change Nat.bit b (bitsW w).val = Nat.bit b (Decoder.nat.decode w)
      rw [ih.1]
    · simp [bitsW,ih.2,Nat.mul_add]

def intW (w : List Bool) : Work ℤ :=
  let z := bitsW w.tail
  ⟨if w.headD false then -(z.val:ℤ) else z.val,z.steps+4⟩

theorem intW_spec (w : List Bool) :
    (intW w).val = decodeIntBin w ∧ (intW w).steps ≤ 3*w.length+4 := by
  simp only [intW,decodeIntBin,(bitsW_spec _).1,(bitsW_spec _).2]
  constructor
  · trivial
  · cases w <;> simp <;> omega

def frameW : List Bool → Work (List Bool × List Bool)
  | true::b::w =>
    let z := frameW w
    ⟨(b::z.val.1,z.val.2),z.steps+3⟩
  | false::w => ⟨([],w),1⟩
  | _ => ⟨([],[]),1⟩

theorem frameW_spec (w : List Bool) :
    (frameW w).val = (undelimit w,dropDelimited w) ∧
    (frameW w).steps ≤ 3*w.length+1 ∧ (frameW w).val.1.length ≤ w.length := by
  induction w using frameW.induct with
  | case1 b w ih =>
    constructor
    · simp [frameW,ih.1,undelimit,dropDelimited]
    · simp only [frameW,List.length_cons]
      constructor
      · omega
      · omega
  | case2 w => simp [frameW,undelimit,dropDelimited]
  | case3 => simp [frameW,undelimit,dropDelimited]

theorem frameW_drop_lt {w : List Bool} (h : w ≠ []) : (frameW w).val.2.length < w.length := by
  rw [(frameW_spec w).1]
  exact length_dropDelimited_lt h

def intListW (w : List Bool) : Work (List ℤ) :=
  if h : w = [] then ⟨[],0⟩ else
    let a := frameW w
    let n := intW a.val.1
    let r := intListW a.val.2
    ⟨n.val::r.val,a.steps+n.steps+r.steps+2⟩
termination_by w.length
decreasing_by exact frameW_drop_lt h

theorem intListW_spec (w : List Bool) :
    (intListW w).val = (frames w).map decodeIntBin ∧
    (intListW w).steps ≤ 8*(w.length+1)^2 := by
  induction w using intListW.induct with
  | case1 => rw [intListW]; simp
  | case2 w hw a ih =>
    dsimp [a] at ih
    rw [intListW, dif_neg hw,frames_of_ne_nil hw]
    simp only
    have ha := frameW_spec w
    have hd := frameW_drop_lt hw
    have hn := intW_spec (frameW w).val.1
    constructor
    · rw [hn.1,ih.1,ha.1]
      rfl
    · have h1 := ha.2.1
      have h2 := ha.2.2
      have h3 := hn.2
      have hr := ih.2
      have h4 : 8*((frameW w).val.2.length+1)^2 ≤ 8*w.length^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      calc
        _ ≤ (3*w.length+1)+(3*w.length+4)+8*w.length^2+2 := by omega
        _ ≤ 8*(w.length+1)^2 := by nlinarith

def boolListW (w : List Bool) : Work (List Bool) :=
  if h : w = [] then ⟨[],0⟩ else
    let a := frameW w
    let r := boolListW a.val.2
    ⟨a.val.1.headD false :: r.val,a.steps+r.steps+2⟩
termination_by w.length
decreasing_by exact frameW_drop_lt h

theorem boolListW_spec (w : List Bool) :
    (boolListW w).val = (frames w).map (fun b => b.headD false) ∧
    (boolListW w).steps ≤ 8*(w.length+1)^2 := by
  induction w using boolListW.induct with
  | case1 => rw [boolListW]; simp
  | case2 w hw a ih =>
    dsimp [a] at ih
    rw [boolListW,dif_neg hw,frames_of_ne_nil hw]
    simp only
    have ha := frameW_spec w
    have hd := frameW_drop_lt hw
    constructor
    · rw [ih.1,ha.1]; rfl
    · have h1 := ha.2.1
      have hr := ih.2
      have h4 : 8*((frameW w).val.2.length+1)^2 ≤ 8*w.length^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      calc
        _ ≤ (3*w.length+1)+8*w.length^2+2 := by omega
        _ ≤ 8*(w.length+1)^2 := by nlinarith

#print axioms boolListW_spec
#print axioms intListW_spec
end PCTSP.RuntimeCodecWork
