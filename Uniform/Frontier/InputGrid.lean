module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import Uniform.Frontier.TrimSpec
public import Uniform.Frontier.LayoutTime

@[expose] public section


/-!
Use exactly the integer grid of Time.RootTrim. This input conversion
uses the product of denominators, including for non-unit Cut entries.
The separate packed-law serializer can continue to use an LCM.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time Finset Turing.MultiTapeTM ComputableInPolyTime

def integral (qs : List ℚ) :=
  let d := scale qs
  (d,qs.map (Codec.numerator d))

abbrev integralEnc := encProd encNat (encList encNat)

theorem integral_time : ComputableInPolyTime integral Compress.wEnc integralEnc := by
  have d : ComputableInPolyTime scale Compress.wEnc encNat :=
    binary_prod.comp (.map rat_den)
  exact d.prod (mapWithInput (f := fun qs => Codec.numerator (scale qs)) id'
    (Codec.numerator_time (d.comp (fst _ _)) (snd _ _)))

theorem scale_eq (I : Input) : scale (List.ofFn I.r) = Root.scale I := by
  rw [scale,List.map_ofFn,List.prod_ofFn]
  rfl

theorem numerator_eq (I : Input) (l : Fin I.l) :
    Codec.numerator (Root.scale I) (I.r l) = Root.weight I l := by
  have h : (0 : ℚ) ≤ I.r l := Rat.cast_nonneg.mp (I.cut.1 l)
  have dvd : (I.r l).den ∣ Root.scale I :=
    dvd_prod_of_mem (fun j => (I.r j).den) (mem_univ l)
  have hq := congrArg (fun q : ℚ => (q : ℝ)) (Codec.numerator_eq h dvd)
  simp only [Rat.cast_mul,Rat.cast_natCast,Root.weight_val] at hq
  exact_mod_cast hq.symm

theorem integral_spec (I : Input) :
    integral (List.ofFn I.r) = (Root.scale I,List.ofFn (Root.weight I)) := by
  simp only [integral,scale_eq,List.map_ofFn,Function.comp_def,numerator_eq]

/-- Every stored integer here fits the original bound of input length
plus one bit. This also covers a grid with no coordinates. -/
theorem grid_small (I : Input) : Root.scale I < 2^(I.size+1) ∧
    ∀ l, Root.weight I l < 2^(I.size+1) := by
  have hl := I.lower
  have hscale : Root.scale I ≤ 2^(∑ i,I.u i) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun j _ => (digits_spec (I.r j).den).le)
  refine ⟨hscale.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),?_⟩
  intro l
  have hv : I.v l ≤ ∑ j, I.v j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  have ht : (∏ i ∈ univ.erase l, (I.r i).den) ≤ Root.scale I :=
    (Nat.le_mul_of_pos_right _ (I.r l).den_pos).trans_eq (prod_erase_mul _ _ (mem_univ l))
  refine (Nat.mul_le_mul (show (I.r l).num.natAbs ≤ 2^(I.v l) from (digits_spec _).le)
    (ht.trans hscale)).trans_lt ?_
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

#print axioms integral_spec
#print axioms grid_small
#print axioms integral_time
end WTAP.Frontier.Raw
