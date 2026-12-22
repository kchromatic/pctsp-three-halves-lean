module

public import Uniform.Frontier.Stages
public import Uniform.Frontier.BreaksTime

@[expose] public section


/-!
Cost of materializing a choice for a piece. The threshold is in binary.
All vertex and row addresses are bounded by explicit table lengths.
-/
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw Price Turing.MultiTapeTM ComputableInPolyTime

theorem firstOr_time : ComputableInPolyTime (fun z : List ℕ × ℕ => firstOr z.1 z.2)
    (encProd scoresEnc encUnary) encUnary := by
  have m : ComputableInPolyTime (fun xs : List ℕ => xs.foldl min (xs.getD 0 0))
      scoresEnc encUnary := by
    refine foldlWith_of_bounded_growth (encA := encUnary) (encL := scoresEnc)
      (encB := encUnary) (par := fun xs : List ℕ => xs) (list := fun xs => xs)
      (step := fun _ => min) id' id' (listGetDWithInput id' (const 0) 0)
      (unary_min.comp ((fst _ _).snd'.prod (snd _ _)))
      (growth := fun xs => (scoresEnc xs).length) .self ?_
    intro xs acc y _
    simp only [encUnary_apply,List.length_replicate]
    omega
  have xs := fst scoresEnc encUnary
  have h := ((length_list encUnary).comp xs).decide_eq' (const 0)
  apply (h.ite (snd _ _) (m.comp xs)).of_enc_eq
  intro z
  simp [firstOr]

variable {γ : Type} {src : γ ↪ Tape} {x : γ → Prepared} {l b e : γ → ℕ}
    (hx : ComputableInPolyTime x src preparedEnc)
    (hl : ComputableInPolyTime l src encUnary) (hb : ComputableInPolyTime b src encNat)

include hx hl hb
theorem flag_time (he : ComputableInPolyTime e src encUnary) (c : Choice) :
    ComputableInPolyTime (fun z => flag (x z) (l z) (b z) c (e z)) src encBool :=
  bool_and.comp ((arm_time hx hl he c.2).prod
    (bool_or.comp ((const (!c.1)).prod (binary_le' hb (keep_time hx hl he)))))

theorem segment_time (c : Choice) :
    ComputableInPolyTime (fun z => segment (x z) (l z) (b z) c) src Compress.keyEnc := by
  have p := fst src encUnary
  exact listTabulate (g := fun z => flag (x z) (l z) (b z) c) (edges_time hx)
    (flag_time (hx.comp p) (hl.comp p) (hb.comp p) (snd _ _) c)

theorem sources_time (c : Choice) :
    ComputableInPolyTime (fun z => sources (x z) (l z) (b z) c) src scoresEnc := by
  have p := fst src encUnary
  have i := snd src encUnary
  have es := filterWithInput (test := fun z => flag (x z) (l z) (b z) c)
    (ComputableInPolyTime.range.comp (edges_time hx))
    (flag_time (hx.comp p) (hl.comp p) (hb.comp p) i c)
  exact mapWithInput (f := fun z => source (x z)) es
    (listGetDWithInput (hx.comp p).fst'.snd'.fst' i (0,0)).fst'

theorem stage_time (c : Choice) :
    ComputableInPolyTime (fun z => stage (x z) (l z) (b z) c) src encUnary := by
  have d := listGetDWithInput hx.snd'.fst'.fst' hl 0
  exact (const (encOut := encBool) c.1).ite (firstOr_time.comp ((sources_time hx hl hb c).prod d)) d

#print axioms segment_time
#print axioms stage_time
end WTAP.Frontier.Trimming
