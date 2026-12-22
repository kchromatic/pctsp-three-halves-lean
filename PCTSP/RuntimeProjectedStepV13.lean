module

public import PCTSP.ProjectedValueV13
public import PCTSP.RuntimeDirectionSpecV9
public import PCTSP.RuntimeGrowthTapeSizeV9

@[expose] public section

/-! Binary rational implementation of the price oracle, affine evaluation
and projected update. The size check has no effect on a valid run. -/
namespace PCTSP.RuntimeProjected
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDirection (Params paramsEnc)
open ProjectedBoxV12
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false

abbrev Oracle := Params → Mask
abbrev Timed (f : Oracle) := ComputableInPolyTime f paramsEnc maskEnc
abbrev Cell := List ℚ × Mask
abbrev cellEnc := encProd ratListEnc maskEnc
abbrev Task := Params × ℕ
abbrev taskEnc := encProd paramsEnc encUnary
abbrev PriceInput := Params × List ℚ
abbrev priceEnc := encProd paramsEnc ratListEnc

def edges (a : Params) : ℕ := a.2.1.2.length
def rows (a : Params) : ℕ := a.2.2.length
def square (a : Params) : ℕ := rows a * (edges a + 2)^2
def rounds (a : Params) : ℕ := (rows a)^3 * square a
def ceilNat (x : ℚ) : ℕ := ⌈x⌉.toNat
def start (a : Params) : ℕ := exponent ((edges a : ℚ) * a.1.2.2.2.sum)
def width (a : Params) : ℕ := ((ceilNat a.1.2.2.2.sum + 1) * (2 * square a)).size
def cap (a : Params) : ℕ := 2 * (rows a * (2 * (3 * width a + 3) + 1)) + 1 + 3 * edges a

def priced (a : Params) (p : List ℚ) : List ℚ :=
  RuntimeDirection.tariff (((a.1.1,(a.1.2.1,(a.1.2.2.1,p))),a.2),[]) []
def ordinary (a : Params) (l : List ℚ) : Params :=
  ((a.1.1,(a.1.2.1,(l,[]))),(a.2.1,[]))
def query (f : Oracle) (a : Params) (p : List ℚ) : Cell :=
  let s := (p,f (ordinary a (priced a p)))
  if (cellEnc s).length ≤ cap a then s else ([],[])
def objective (a : Params) (s : Cell) : ℚ :=
  maskedSum s.2 (priced a s.1) - 2 * s.1.sum
def changeAt (t : Task) (s : Cell) (i : ℕ) : ℚ :=
  let C := t.1.2.2.getD i []
  let rate := (maskCount (maskAnd s.2 (cutMask t.1.2.1 C)) : ℚ) - 2
  let eta := ((2^t.2 : ℕ) : ℚ) / (2 * (square t.1 : ℚ))
  ProjectedGradientV12.clip (t.1.1.2.2.2.getD i 0) (s.1.getD i 0 + eta * rate)
def change (t : Task) (s : Cell) : List ℚ :=
  (List.range (rows t.1)).map (changeAt t s)

theorem edges_time : ComputableInPolyTime edges paramsEnc encUnary :=
  (length_list edgeEnc).comp (id' (encIn := paramsEnc)).snd'.fst'.snd'
theorem rows_time : ComputableInPolyTime rows paramsEnc encUnary :=
  (length_list maskEnc).comp (id' (encIn := paramsEnc)).snd'.snd'
theorem square_time : ComputableInPolyTime square paramsEnc encUnary := by
  let h := unary_add' edges_time (const 2)
  unfold square
  simpa only [square,pow_two] using unary_mul' rows_time (unary_mul' h h)
theorem rounds_time : ComputableInPolyTime rounds paramsEnc encUnary := by
  unfold rounds
  simpa only [rounds,pow_succ,pow_zero,one_mul] using
    unary_mul' (unary_mul' (unary_mul' rows_time rows_time) rows_time) square_time
theorem ceil_time : ComputableInPolyTime ceilNat encRat encNat := by
  apply (intBin_toNat.comp (intBin_neg.comp (rat_floor.comp rat_neg))).of_enc_eq
  intro x
  change encNat (-⌊-x⌋).toNat = encNat ⌈x⌉.toNat
  rw [Int.floor_neg,neg_neg]
theorem start_time : ComputableInPolyTime start paramsEnc encUnary := by
  let t := rat_sum.comp (id' (encIn := paramsEnc)).fst'.snd'.snd'.snd'
  let u := rat_mul' (rat_natCast.comp (unary_to_binary.comp edges_time)) t
  exact binary_size.comp (binary_sub' (ceil_time.comp u) (const 1))
theorem width_time : ComputableInPolyTime width paramsEnc encUnary := by
  let t := rat_sum.comp (id' (encIn := paramsEnc)).fst'.snd'.snd'.snd'
  exact binary_size.comp (binary_mul' (binary_add' (ceil_time.comp t) (const 1))
    (binary_mul' (const 2) (unary_to_binary.comp square_time)))
theorem cap_time : ComputableInPolyTime cap paramsEnc encUnary := by
  let w := unary_add' (unary_mul' (const 3) width_time) (const 3)
  let r := unary_mul' rows_time (unary_add' (unary_mul' (const 2) w) (const 1))
  exact unary_add' (unary_add' (unary_mul' (const 2) r) (const 1)) (unary_mul' (const 3) edges_time)
theorem priced_time : ComputableInPolyTime (fun x : PriceInput => priced x.1 x.2)
    priceEnc ratListEnc := by
  let x := id' (encIn := priceEnc)
  let y := x.fst'.fst'
  let p := (y.fst'.prod (y.snd'.fst'.prod (y.snd'.snd'.fst'.prod x.snd'))).prod x.fst'.snd'
  exact RuntimeDirection.tariff_time.comp ((p.prod (const [])).prod (const []))
theorem ordinary_time : ComputableInPolyTime (fun x : PriceInput => ordinary x.1 x.2)
    priceEnc paramsEnc := by
  let x := id' (encIn := priceEnc)
  let y := x.fst'.fst'
  exact (y.fst'.prod (y.snd'.fst'.prod (x.snd'.prod (const [])))).prod
    (x.fst'.snd'.fst'.prod (const []))
variable {f : Oracle}
theorem query_time (hf : Timed f) : ComputableInPolyTime (fun x : PriceInput => query f x.1 x.2)
    priceEnc cellEnc := by
  let x := id' (encIn := priceEnc)
  let s := x.snd'.prod (hf.comp (ordinary_time.comp (x.fst'.prod priced_time)))
  exact (unary_le' ((encoding_length cellEnc).comp s) (cap_time.comp x.fst')).ite_decide s (const ([],[]))
theorem objective_time : ComputableInPolyTime (fun x : Params × Cell => objective x.1 x.2)
    (encProd paramsEnc cellEnc) encRat := by
  let x := id' (encIn := encProd paramsEnc cellEnc)
  let l := priced_time.comp (x.fst'.prod x.snd'.fst')
  exact rat_sub' (maskedSum_time.comp (x.snd'.snd'.prod l)) (rat_mul' (const 2) (rat_sum.comp x.snd'.fst'))
theorem changeAt_time : ComputableInPolyTime (fun x : (Task × Cell) × ℕ => changeAt x.1.1 x.1.2 x.2)
    (encProd (encProd taskEnc cellEnc) encUnary) encRat := by
  let x := id' (encIn := encProd (encProd taskEnc cellEnc) encUnary)
  let a := x.fst'.fst'.fst'
  let s := x.fst'.snd'
  let C := listGetDWithInput a.snd'.snd' x.snd' []
  let cut := cutMask_time.comp (a.snd'.fst'.prod C)
  let n := maskCount_time.comp (maskAnd_time.comp (s.snd'.prod cut))
  let r := rat_sub' (rat_natCast.comp (unary_to_binary.comp n)) (const 2)
  let eta := rat_div' (rat_natCast.comp (binary_pow' (const 2) x.fst'.fst'.snd'))
    (rat_mul' (const 2) (rat_natCast.comp (unary_to_binary.comp (square_time.comp a))))
  let q := rat_add' (listGetDWithInput s.fst' x.snd' 0) (rat_mul' eta r)
  let h := rat_min.comp ((listGetDWithInput a.fst'.snd'.snd'.snd' x.snd' 0).prod
    (rat_max.comp ((const 0).prod q)))
  exact h.of_enc_eq (by intro x; rfl)
theorem change_time : ComputableInPolyTime (fun x : Task × Cell => change x.1 x.2)
    (encProd taskEnc cellEnc) ratListEnc := by
  let h := listTabulate (g := fun (x : Task × Cell) i => changeAt x.1 x.2 i) (rows_time.comp (fst taskEnc cellEnc).fst') changeAt_time
  exact h.of_enc_eq (by intro x; rfl)

end PCTSP.RuntimeProjected
