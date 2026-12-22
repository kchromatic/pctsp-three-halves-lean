module

public import PCTSP.RuntimeOddCutV8
public import PCTSP.ActiveJoinStepV8

@[expose] public section

/-! Raw encoded exact forward ray shooting. Endpoints of the search,
denominators and all signed coordinates use binary encodings; the
specified number of bisection rounds is unary. -/
namespace PCTSP.RuntimeRay
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open PCTSP.RuntimeOddCut

abbrev Static := Net × Mask
abbrev Input := Static × (Point × (List ℤ × (ℕ × ℕ)))
abbrev staticEnc := encProd netEnc maskEnc
abbrev inputEnc := encProd staticEnc (encProd pointEnc
  (encProd (encList encIntBin) (encProd encNat encUnary)))
abbrev intervalEnc := encProd encNat encNat
abbrev outputEnc := encSilentOption (encProd pointEnc rowEnc)

def linear (x : Point) (v : List ℤ) (b a : ℤ) : Point :=
  (b*x.1, (List.range x.2.length).map fun i => b*x.2.getD i 0-a*v.getD i 0)

/-- Slack of a raw row. A cut mask crosses an edge precisely when the
two endpoint bits differ; every labelled edge is checked once. -/
def cutSum (g : Net) (x : Point) (s : Mask) : ℤ :=
  ((List.range g.2.length).map fun i =>
    if s.getD (record g i).1.1 false = s.getD (record g i).1.2 false then 0
    else x.2.getD i 0).sum

def eval (g : Net) (x : Point) (r : Row) : ℤ :=
  if r.1.1 then cutSum g x r.2.2 - x.1
  else if r.1.2 then x.1 - x.2.getD r.2.1 0 else x.2.getD r.2.1 0

def high (p : Input) : ℕ := p.2.2.2.1^2 * p.2.1.1.toNat + 1

def probe (p : Input) (k : ℕ) : Point :=
  linear p.2.1 p.2.2.1 ((p.2.2.2.1 : ℤ)^2) k

def passes (p : Input) (k : ℕ) : Bool :=
  (separate (p.1,probe p k)).isNone

def bisectStep (test : ℕ → Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  let m := (p.1+p.2)/2
  if test m then (m,p.2) else (p.1,m)

theorem bisectStep_spec (test : ℕ → Bool) (f l h : ℕ) :
    ((bisectStep test)^[f] (l,h)).1 = (ActiveJoin.bisect test f l h).1 := by
  induction f generalizing l h with
  | zero => rfl
  | succ f ih =>
    rw [Function.iterate_succ_apply,ActiveJoin.bisect]
    simp only [bisectStep]
    split <;> apply ih

/-- All encoded endpoints fit into a linear bound in the binary width
of the high endpoint, regardless of oracle behavior. -/
theorem interval_bound (test : ℕ → Bool) (f h : ℕ) :
    (intervalEnc ((bisectStep test)^[f] (0,h))).length ≤ 3 * h.size + 1 := by
  have inv : ((bisectStep test)^[f] (0,h)).1 ≤ h ∧ ((bisectStep test)^[f] (0,h)).2 ≤ h := by
    induction f with
    | zero => exact ⟨Nat.zero_le _,le_rfl⟩
    | succ f ih =>
      rw [Function.iterate_succ_apply']
      generalize (bisectStep test)^[f] (0,h) = p at *
      simp only [bisectStep]
      split <;> simp only <;> omega
  have h₁ := Nat.size_le_size inv.1
  have h₂ := Nat.size_le_size inv.2
  simp only [intervalEnc,length_encProd,encNat_apply,Nat.size_eq_bits_len] at h₁ h₂ ⊢
  omega

def bisectIndex (p : Input) : ℕ :=
  ((bisectStep (passes p))^[p.2.2.2.2] (0,high p)).1

def violatingRow (p : Input) : Option Row :=
  separate (p.1,probe p (bisectIndex p + 1))

def snap (p : Input) (r : Row) : Point :=
  linear p.2.1 p.2.2.1 (eval p.1.1 (0,p.2.2.1) r) (eval p.1.1 p.2.1 r)

def defaultRow : Row := ((false,false),0,[])

/-- The actual raw ray operation. It returns the snapped integer point
and the actual row returned by the odd-cut separator. -/
def shoot (p : Input) : Option (Point × Row) :=
  let r := violatingRow p
  if r.isSome then some (snap p (r.getD defaultRow),r.getD defaultRow) else none

section ArithmeticTime
variable {γ : Type} {src : γ ↪ List Bool}
variable {x : γ → Point} {v : γ → List ℤ} {b a : γ → ℤ}
variable (hx : ComputableInPolyTime x src pointEnc)
  (hv : ComputableInPolyTime v src (encList encIntBin))
  (hb : ComputableInPolyTime b src encIntBin)
  (ha : ComputableInPolyTime a src encIntBin)

include hx hv hb ha in
theorem linear_time : ComputableInPolyTime (fun z => linear (x z) (v z) (b z) (a z)) src pointEnc := by
  have p := fst src encUnary
  have i := snd src encUnary
  have head := intBin_mul' hb hx.fst'
  exact head.prod (listTabulate (g := fun z j =>
      b z * (x z).2.getD j 0 - a z * (v z).getD j 0)
    ((length_list encIntBin).comp hx.snd')
    (intBin_sub' (intBin_mul' (hb.comp p) (listGetDWithInput (hx.snd'.comp p) i 0))
      (intBin_mul' (ha.comp p) (listGetDWithInput (hv.comp p) i 0))))

variable {g : γ → Net} {s : γ → Mask} {r : γ → Row}
variable (hg : ComputableInPolyTime g src netEnc)
  (hs : ComputableInPolyTime s src maskEnc)
  (hr : ComputableInPolyTime r src rowEnc)

include hg hx hs in
theorem cutSum_time : ComputableInPolyTime (fun z => cutSum (g z) (x z) (s z)) src encIntBin := by
  have p := fst src encUnary
  have j := snd src encUnary
  have edge := record_time.comp ((hg.comp p).prod j)
  have sm := hs.comp p
  have same := (listGetDWithInput sm edge.fst'.fst' false).decide_eq'
    (listGetDWithInput sm edge.fst'.snd' false)
  have value := listGetDWithInput (hx.snd'.comp p) j (0 : ℤ)
  exact intBin_sum.comp (listTabulate (g := fun z i =>
    if (s z).getD (record (g z) i).1.1 false = (s z).getD (record (g z) i).1.2 false
    then 0 else (x z).2.getD i 0)
    ((length_list edgeEnc).comp hg.snd') ((same.ite (const 0) value).of_enc_eq fun _ => by
      simp only [Function.comp_apply, decide_eq_true_eq]))

include hg hx hr in
theorem eval_time : ComputableInPolyTime (fun z => eval (g z) (x z) (r z)) src encIntBin := by
  have cut := cutSum_time hx hg hr.snd'.snd'
  have value := listGetDWithInput hx.snd' hr.snd'.fst' (0 : ℤ)
  exact hr.fst'.fst'.ite (intBin_sub' cut hx.fst') (hr.fst'.snd'.ite
    (intBin_sub' hx.fst' value) value)

end ArithmeticTime

theorem high_time : ComputableInPolyTime high inputEnc encNat := by
  have h := id' (encIn := inputEnc)
  exact binary_add' (binary_mul' (binary_pow' h.snd'.snd'.snd'.fst' (const 2))
    (intBin_toNat.comp h.snd'.fst'.fst')) (const 1)

theorem probe_time : ComputableInPolyTime (fun z : Input × ℕ => probe z.1 z.2)
    (encProd inputEnc encNat) pointEnc := by
  have h := fst inputEnc encNat
  have k := snd inputEnc encNat
  have M := intBin_natCast.comp h.snd'.snd'.snd'.fst'
  have sq := intBin_pow.comp (M.prod (const 2))
  exact linear_time h.snd'.fst' h.snd'.snd'.fst' sq (intBin_natCast.comp k)

theorem passes_time : ComputableInPolyTime (fun z : Input × ℕ => passes z.1 z.2)
    (encProd inputEnc encNat) encBool := by
  have a := separate_time.comp ((fst inputEnc encNat).fst'.prod probe_time)
  exact (bool_not.comp (optionIsSome a)).of_enc_eq fun _ => by simp [passes]

/-- Generic TM composition theorem for binary intervals with a unary
number of rounds and an arbitrary polynomially computable test. -/
theorem bisect_time {γ : Type} {src : γ ↪ List Bool} {test : γ → ℕ → Bool} {f h : γ → ℕ}
    (ht : ComputableInPolyTime (fun z : γ × ℕ => test z.1 z.2) (encProd src encNat) encBool)
    (hf : ComputableInPolyTime f src encUnary) (hh : ComputableInPolyTime h src encNat) :
    ComputableInPolyTime (fun i => ((bisectStep (test i))^[f i] (0,h i)).1) src encNat := by
  have p := snd src intervalEnc
  have m := binary_div' (binary_add' p.fst' p.snd') (const 2)
  have st : ComputableInPolyTime (fun z : γ × (ℕ × ℕ) => bisectStep (test z.1) z.2)
      (encProd src intervalEnc) intervalEnc :=
    (ht.comp ((fst _ _).prod m)).ite (m.prod p.snd') (p.fst'.prod m)
  have hb := unary_add' (unary_mul' (const 3) (binary_size.comp hh)) (const 1)
  have hl := iterateWith (step := fun z => bisectStep (test z)) id' hf
    ((const 0).prod hh) st hb.polyBounded (fun z i _ => interval_bound (test z) i (h z))
  exact hl.fst'

theorem bisectIndex_time : ComputableInPolyTime bisectIndex inputEnc encNat :=
  bisect_time passes_time (id' (encIn := inputEnc)).snd'.snd'.snd'.snd' high_time

theorem violatingRow_time : ComputableInPolyTime violatingRow inputEnc (encSilentOption rowEnc) := by
  have h := id' (encIn := inputEnc)
  exact separate_time.comp (h.fst'.prod
    (probe_time.comp (h.prod (binary_add' bisectIndex_time (const 1)))))

/-- Certified exact TM time for the complete raw ray search and snap. -/
theorem shoot_time : ComputableInPolyTime shoot inputEnc outputEnc := by
  have h := id' (encIn := inputEnc)
  have r := optionGetDWithInput violatingRow_time (const defaultRow)
  have g := h.fst'.fst'
  have x := h.snd'.fst'
  have v := h.snd'.snd'.fst'
  have b := eval_time ((const (0 : ℤ)).prod v) g r
  have a := eval_time x g r
  have result := (linear_time x v b a).prod r
  exact (optionIsSome violatingRow_time).ite
    ((optionSome (encProd pointEnc rowEnc)).comp result) (const none)

#print axioms shoot_time
end PCTSP.RuntimeRay
