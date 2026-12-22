module

public import Uniform.Frontier.ScheduleNumbers

@[expose] public section


/-!
Cost of generating the numerical arrays from the computed context
and the selected profiles. The branch data are part of the time input.
-/
namespace WTAP.Frontier.ScheduleData
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

abbrev pricingEnc := encProd encBool (encList (encList curveEnc))
abbrev jobEnc := encProd contextEnc pricingEnc

theorem factor_time : ComputableInPolyTime factor encBool encNat :=
  (id' (encIn := encBool)).ite (const 547358) (const 323)

theorem denominator_time : ComputableInPolyTime denominator jobEnc encNat := by
  have z := id' (encIn := jobEnc)
  exact binary_mul' (z.snd'.fst'.ite (const 1000000) (const 500)) z.fst'.snd'.fst'

theorem tolerance_time : ComputableInPolyTime tolerance jobEnc encNat := by
  have z := id' (encIn := jobEnc)
  exact binary_mul' (z.snd'.fst'.ite (const 48711) (const 25)) z.fst'.snd'.fst'

theorem banks_time : ComputableInPolyTime banks jobEnc (encList encNat) := by
  have z := fst jobEnc rowEnc
  have k := binary_mul' (const 2) (factor_time.comp z.snd'.fst')
  exact mapWithInput (f := fun z : Job => fun p : Row => 2 * factor z.2.1 * p.2.1)
    (id' (encIn := jobEnc)).fst'.snd'.snd' (binary_mul' k (snd jobEnc rowEnc).snd'.fst')

theorem demand_time {γ : Type} {src : γ ↪ Tape} {z : γ → Job} {e i : γ → ℕ}
    (hz : ComputableInPolyTime z src jobEnc) (he : ComputableInPolyTime e src encUnary)
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun u => demand (z u) (e u) (i u)) src encNat := by
  have c := counts_time he hi hz.fst'.snd'.snd'
  have t := listGetDWithInput (listGetDWithInput hz.snd'.snd' he []) hi []
  have k := factor_time.comp hz.snd'.fst'
  have q := c.snd'.snd'
  have p := hz.snd'.fst'.ite (payout_time t hz.fst'.snd'.fst' q) (binary_mul' (const 25) q)
  exact binary_add' (binary_mul' k c.snd'.fst') (min_time (binary_mul' k c.fst') p)

#print axioms banks_time
#print axioms demand_time
end WTAP.Frontier.ScheduleData
