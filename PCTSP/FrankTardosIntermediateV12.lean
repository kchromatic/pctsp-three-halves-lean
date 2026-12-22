module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import PCTSP.FrankTardosWorkV12

@[expose] public section

/-! Intermediate bit lengths of the counted rational weight reduction.
We use the existing bounded integer prefix solely in the proof. The
counted implementation does not form the clearing denominator. -/
namespace PCTSP.FrankTardos
open WTAP.Frontier Turing.MultiTapeTM ComputableInPolyTime RuntimeStrong ExecutableGrowthV8.Counted
set_option maxHeartbeats 1500000

abbrev prefixInputEnc := encProd ftInputEnc encUnary
abbrev ratStateEnc := encProd (encList encRat) rawVecEnc

def rawPrefix (a : RawInput × ℕ) : RawState :=
  (rawStep a.1.1)^[min a.2 a.1.2.length] (rawInitial a.1)

theorem rawPrefix_time : ComputableInPolyTime rawPrefix (encProd rawInputEnc encUnary) rawStateEnc := by
  let a := id' (encIn := encProd rawInputEnc encUnary)
  have f := a.fst'.fst'
  have k := unary_min' a.snd' ((length_list encIntBin).comp a.fst'.snd')
  exact iterateWith (step := rawStep) f k (rawInitial_time.comp a.fst') rawStep_time
    (rawCap_poly.comp a.fst'.polyBounded_length)
    (fun z i hi => rawIter_bits z.1 i (hi.trans (min_le_right _ _)))

def ftScale (x : FTInput) : ℚ := (scale (x.2.1++x.2.2):ℚ)⁻¹

theorem ftScale_time : ComputableInPolyTime ftScale ftInputEnc encRat := by
  let x := id' (encIn := ftInputEnc)
  have hs : ComputableInPolyTime scale (encList encRat) encNat :=
    binary_prod.comp (map rat_den)
  exact rat_inv' (rat_natCast.comp (hs.comp ((listAppend encRat).comp (x.snd'.fst'.prod x.snd'.snd'))))

theorem scaleState_time : ComputableInPolyTime (fun z : ℚ × RawState => scaleState z.1 z.2)
   (encProd encRat rawStateEnc) ratStateEnc := by
  let z := id' (encIn := encProd encRat rawStateEnc)
  have h := mapWithInput (f := fun z (a : ℤ) => z.1*(a:ℚ)) z.snd'.fst'
    (rat_mul' (fst _ _).fst' (rat_intCast.comp (snd _ _)))
  exact h.prod z.snd'.snd'

def ratPrefix (x : FTInput × ℕ) : RatState :=
  (ratStep x.1.1)^[min x.2 (x.1.2.1++x.1.2.2).length] (ratInitial (x.1.2.1++x.1.2.2))

theorem ratPrefix_eq_rawPrefix (x : FTInput × ℕ) :
    ratPrefix x = scaleState (ftScale x.1) (rawPrefix (rawFTInput x.1,x.2)) := by
  have hc : 0 < ftScale x.1 := inv_pos.mpr (by exact_mod_cast (scale_spec _).1)
  unfold ratPrefix rawPrefix
  rw [ratInitial_clear]
  rw [ratIter_scale _ _ (show 0 < (scale (x.1.2.1++x.1.2.2):ℚ)⁻¹ from hc)]
  simp [scaleState,rawInitial,rawFTInput,Active.clear,ftScale]

theorem ratPrefix_time : ComputableInPolyTime ratPrefix prefixInputEnc ratStateEnc := by
  let x := id' (encIn := prefixInputEnc)
  exact (scaleState_time.comp ((ftScale_time.comp x.fst').prod
    (rawPrefix_time.comp ((rawFTInput_time.comp x.fst').prod x.snd')))).of_enc_eq
    (fun a => congrArg ratStateEnc (ratPrefix_eq_rawPrefix a))

/-- Uniform polynomial bit bound on the rational residual and integer
accumulator after each prefix; the round counter is unary bounded by
the number of weights. -/
theorem ratPrefixes_bits :
    PolyBounded (fun x : FTInput => (ftInputEnc x).length)
      (fun x => (((List.range ((x.2.1++x.2.2).length+1)).map fun k =>
        (ratStateEnc ((ratStep x.1)^[k] (ratInitial (x.2.1++x.2.2)))).length).foldl max 0)) := by
  let M (x : FTInput) := (x.2.1++x.2.2).length
  obtain ⟨C,d,h⟩ := ratPrefix_time.polyBounded_length.exists_le
  refine PolyBounded.of_forall_le (C*3^d) d ?_
  intro x
  apply List.foldl_max_le (Nat.zero_le _)
  intro z hz
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
  have hk' : k ≤ M x := by exact Nat.lt_succ_iff.mp (List.mem_range.mp hk)
  have hh := h (x,k)
  have hlen : (prefixInputEnc (x,k)).length ≤ 3*(ftInputEnc x).length+1 := by
    have hm : M x ≤ (ftInputEnc x).length := by
      have h1 := Cslib.Encoding.length_le_length_encList encRat x.2.1
      have h2 := Cslib.Encoding.length_le_length_encList encRat x.2.2
      unfold M
      rw [List.length_append]
      change _ ≤ (encProd encUnary (encProd (encList encRat) (encList encRat)) x).length
      rw [length_encProd,length_encProd]
      omega
    change (encProd ftInputEnc encUnary (x,k)).length ≤ _
    rw [length_encProd]
    simp only [encUnary_apply,List.length_replicate]
    omega
  have hp : (ratPrefix (x,k)) = (ratStep x.1)^[k] (ratInitial (x.2.1++x.2.2)) := by
    unfold ratPrefix
    rw [min_eq_left hk']
  rw [← hp]
  exact hh.trans (by
    have hp := Nat.pow_le_pow_left (show (prefixInputEnc (x,k)).length+1 ≤ 3*((ftInputEnc x).length+1) by omega) d
    rw [mul_pow] at hp
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left C hp)

theorem ratPrefix_bits_each :
    ∃ (C e : ℕ), ∀ (x : FTInput) (k : ℕ), k ≤ (x.2.1++x.2.2).length →
      (ratStateEnc ((ratStep x.1)^[k] (ratInitial (x.2.1++x.2.2)))).length ≤
        C*((ftInputEnc x).length+1)^e := by
  obtain ⟨C,e,h⟩ := ratPrefixes_bits.exists_le
  refine ⟨C,e,fun x k hk => ?_⟩
  apply le_trans (List.mem_le_foldl_max ?_) (h x)
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩

/-- Counted weight reduction in the exact graph/family packing
interface, with no numerical weight dependence in the operation bound. -/
theorem exists_countedReduce :
    ∃ (reduceW : RuntimeStrong.Params → Work RuntimeStrong.Weights) (C e : ℕ),
      (∀ p, (reduceW p).val = RuntimeStrong.reduce nativeCompress p) ∧
      ∀ p : RuntimeStrong.Params,
        (RuntimeStrong.weights p).1.length = RuntimeStrong.m p →
        (RuntimeStrong.weights p).2.length = RuntimeStrong.s p →
        (reduceW p).steps ≤
          let d := RuntimeStrong.m p+RuntimeStrong.s p
          let N := d*(RuntimeStrong.m p+1)+1
          d*(stepCap C e d N)+5*d+2+4*(d+1) := by
  obtain ⟨f,C,e,h⟩ := exists_countedCompress
  let reduceW (p : RuntimeStrong.Params) : Work RuntimeStrong.Weights :=
    let w := f (RuntimeStrong.ftInput p)
    ⟨w.val,w.steps+4*(RuntimeStrong.m p+RuntimeStrong.s p+1)⟩
  refine ⟨reduceW,C,e,?_,?_⟩
  · intro p
    exact (h (RuntimeStrong.ftInput p)).1
  · intro p hp hq
    have hh := (h (RuntimeStrong.ftInput p)).2
    change (f (RuntimeStrong.ftInput p)).steps ≤
      ((RuntimeStrong.weights p).1++(RuntimeStrong.weights p).2).length*
        stepCap C e ((RuntimeStrong.weights p).1++(RuntimeStrong.weights p).2).length
          ((RuntimeStrong.m p+RuntimeStrong.s p)*(RuntimeStrong.m p+1)+1)+
      5*((RuntimeStrong.weights p).1++(RuntimeStrong.weights p).2).length+2 at hh
    simp only [List.length_append,hp,hq] at hh
    exact Nat.add_le_add_right hh _

#print axioms exists_countedReduce
#print axioms ratPrefix_bits_each
#print axioms ratPrefix_time
#print axioms ratPrefixes_bits
end PCTSP.FrankTardos
