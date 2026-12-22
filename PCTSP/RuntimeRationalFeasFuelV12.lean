module

public import PCTSP.IntegerThresholdV12
public import PCTSP.RationalEllipsoidDetV12

@[expose] public section

namespace PCTSP.RuntimeRationalFeasV12
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RationalEllipsoid (H shrinkBlock stopCount shrinkBlocks)
open RuntimeIntegerThreshold (upperInt upperInt_time)

abbrev Params := RuntimeDirection.Params
abbrev paramsEnc := RuntimeDirection.paramsEnc

def dim (a : Params) : ℕ := a.2.1.2.length

/-- The factor 1 allows the dimension-zero center to be tested as well. The
factorial in the manuscript is upper bounded by m^m so binary exponentiation
suffices; only the binary length is subsequently written in unary. -/
def fuel (a : Params) : ℕ :=
  1 + shrinkBlock (dim a) * Nat.size
    ((2*dim a)^(dim a) * (dim a)^(dim a) * (4*(1+upperInt a))^(dim a))

theorem dim_time : ComputableInPolyTime dim paramsEnc encUnary :=
  RuntimeDiscountedOptimize.dims_time.fst'

theorem shrinkBlock_time : ComputableInPolyTime shrinkBlock encUnary encUnary := by
  have h := unary_mul' (const 128) ((unary_pow 5).comp id')
  refine h.of_enc_eq fun m => ?_
  congr 1
  simp only [shrinkBlock,H,Function.comp_apply]
  ring

theorem fuel_time : ComputableInPolyTime fuel paramsEnc encUnary := by
  let m := unary_to_binary.comp dim_time
  let f1 := binary_pow' (binary_mul' (const 2) m) dim_time
  let f2 := binary_pow' m dim_time
  let f3 := binary_pow' (binary_mul' (const 4) (binary_add' (const 1) upperInt_time)) dim_time
  exact unary_add' (const 1) (unary_mul' (shrinkBlock_time.comp dim_time)
    (binary_size.comp (binary_mul' (binary_mul' f1 f2) f3)))

theorem fuel_ge_stopCount (a : Params) : stopCount (dim a) (upperInt a) ≤ fuel a := by
  unfold stopCount shrinkBlocks fuel
  have hh : (2*dim a)^dim a * (dim a).factorial * (4*(1+upperInt a))^dim a ≤
      (2*dim a)^dim a * (dim a)^dim a * (4*(1+upperInt a))^dim a :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.factorial_le_pow _))
  have hs := Nat.size_le_size hh
  exact (Nat.mul_le_mul_left _ hs).trans (Nat.le_add_left _ _)

theorem fuel_pos (a : Params) : 0 < fuel a := by unfold fuel; omega

end PCTSP.RuntimeRationalFeasV12
