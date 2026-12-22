module

public import Uniform.Frontier.Keep

@[expose] public section


/-!
Cost of the ordered sums and residual capacities. In particular no
loop is indexed by the value of the common denominator.
-/
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw Turing.MultiTapeTM ComputableInPolyTime

variable {γ : Type} {src : γ ↪ Tape} {x : γ → Prepared} {l e : γ → ℕ}
    (hx : ComputableInPolyTime x src preparedEnc)
    (hl : ComputableInPolyTime l src encUnary) (he : ComputableInPolyTime e src encUnary)

include hx
theorem edges_time : ComputableInPolyTime (fun z => edges (x z)) src encUnary :=
  (length_list rankedEnc).comp hx.fst'.snd'.fst'

theorem links_time : ComputableInPolyTime (fun z => links (x z)) src encUnary :=
  (length_list encNat).comp hx.snd'.snd'.snd'

include hl
theorem weight_time : ComputableInPolyTime (fun z => weight (x z) (l z)) src encNat :=
  listGetDWithInput hx.snd'.snd'.snd' hl 0

theorem priority_time : ComputableInPolyTime (fun z => priority (x z) (l z)) src encUnary :=
  listGetDWithInput hx.snd'.fst'.snd'.fst' hl 0

section
include he
theorem arm_time (j : Bool) :
    ComputableInPolyTime (fun z => onArm (x z) (l z) j (e z)) src encBool := by
  have p := listGetDWithInput hx.snd'.fst'.snd'.snd' hl ([],[])
  cases j
  · exact listGetDWithInput p.fst' he false
  · exact listGetDWithInput p.snd' he false

theorem mass_time :
    ComputableInPolyTime (fun z => mass (x z) (l z) (e z)) src encNat :=
  (bool_or.comp ((arm_time hx hl he false).prod (arm_time hx hl he true))).ite
    (weight_time hx hl) (const 0)

theorem earlier_time :
    ComputableInPolyTime (fun z => earlier (x z) (l z) (e z)) src encNat := by
  have p := fst src encUnary
  have i := snd src encUnary
  have h := unary_lt.comp ((priority_time (hx.comp p) i).prod ((priority_time hx hl).comp p))
  refine binary_sum.comp (listTabulate (g := fun z i =>
    if priority (x z) i < priority (x z) (l z) then mass (x z) i (e z) else 0)
    (links_time hx) ?_)
  apply (h.ite (mass_time (hx.comp p) i (he.comp p)) (const 0)).of_enc_eq
  intro a
  simp

theorem keep_time :
    ComputableInPolyTime (fun z => keep (x z) (l z) (e z)) src encNat := by
  have m := mass_time hx hl he
  have r := binary_sub' hx.snd'.snd'.fst' (earlier_time hx hl he)
  apply ((binary_le' m r).ite m r).of_enc_eq
  intro a
  simp [keep,min_def]
end

theorem amounts_time :
    ComputableInPolyTime (fun z => amounts (x z) (l z)) src (encList encNat) :=
  listTabulate (g := fun z => keep (x z) (l z)) (edges_time hx)
    (keep_time (hx.comp (fst _ _)) (hl.comp (fst _ _)) (snd _ _))

#print axioms amounts_time
end WTAP.Frontier.Trimming
