module

public import Uniform.Frontier.Breaks
public import Uniform.Frontier.KeepTime

@[expose] public section


/-!
Cost of generating the endpoint list and determining a piece's width.
The maximum is always one of its two arguments, so the fold does not
introduce a dependence on the numeric value of the accumulator.
-/
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw Turing.MultiTapeTM ComputableInPolyTime

theorem maximum_time : ComputableInPolyTime (fun xs : List ℕ => xs.foldl max 0)
    (encList encNat) encNat := by
  have a := (fst (encProd (encList encNat) encNat) encNat).snd'
  have b := snd (encProd (encList encNat) encNat) encNat
  refine foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (encB := encNat) (par := fun xs : List ℕ => xs) (list := fun xs => xs)
    (step := fun _ => max) id' id' (const 0) ?_
    (growth := fun xs => (encList encNat xs).length) .self ?_
  · apply ((binary_le' a b).ite b a).of_enc_eq
    intro z
    simp [max_def]
  · intro xs acc y mem
    have h := length_le_encList_of_mem encNat mem
    rcases le_total acc y with hle|hle
    · rw [max_eq_right hle]
      omega
    · rw [max_eq_left hle]
      omega

variable {γ : Type} {src : γ ↪ Tape} {x : γ → Prepared} {l b : γ → ℕ}
    (hx : ComputableInPolyTime x src preparedEnc)
    (hl : ComputableInPolyTime l src encUnary) (hb : ComputableInPolyTime b src encNat)

include hx hl
theorem bounds_time : ComputableInPolyTime (fun z => bounds (x z) (l z)) src (encList encNat) := by
  have cand := (cons encNat).comp ((weight_time hx hl).prod (amounts_time hx hl))
  exact ((ComputableInPolyTime.filter (binary_lt' (const 0) (id' (encIn := encNat)))).comp cand).dedup

include hb
theorem width_time : ComputableInPolyTime (fun z => width (x z) (l z) (b z)) src encNat :=
  binary_sub' hb (maximum_time.comp (filterWithInput (test := fun z a => decide (a < b z))
    (bounds_time hx hl) (binary_lt' (snd _ _) (hb.comp (fst _ _)))))

#print axioms width_time
end WTAP.Frontier.Trimming
