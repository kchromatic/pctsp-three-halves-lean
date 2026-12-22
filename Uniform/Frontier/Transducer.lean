module

public import Uniform.Frontier.Checked

@[expose] public section


/-!
Two total bit algorithms. The general procedure takes the width in
unary, the incidence matrix and the law tape. The final procedure takes
just a pair of tapes, the original instance and a law on its links.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

abbrev Args := ℕ × List Tape × Tape
abbrev argsEnc := encProd encUnary (encProd Compress.keysEnc encBits)
abbrev pairEnc := encProd encBits encBits

def run (x : Args) := serialize (checkedReduce (x.1,x.2.1,read x.1 x.2.2))

def finish (x : Tape × Tape) := run (links x.1,[],x.2)

theorem run_time : ComputableInPolyTime run argsEnc encBits := by
  have x := id' (encIn := argsEnc)
  have readLaw := read_time.comp (x.fst'.prod x.snd'.snd')
  exact serialize_time.comp (checkedReduce_time.comp (x.fst'.prod (x.snd'.fst'.prod readLaw)))

theorem finish_time : ComputableInPolyTime finish pairEnc encBits :=
  run_time.comp ((links_time.comp (fst encBits encBits)).prod ((const []).prod (snd _ _)))

variable {X E : Type} [Fintype X] {lab : Fin (Fintype.card X) ≃ X}
    {D : Law X} {d : ℕ} {a : Tape}

theorem run_eq (p : Packed lab D d a) {rs : List Tape} (h : Masks.Sized (Fintype.card X) rs) :
    run (Fintype.card X,rs,a) = output (Fintype.card X) rs a := by
  obtain ⟨v⟩ := read_view p
  exact congrArg serialize (checkedReduce_eq v.valid h v.width)

theorem run_spec [Fintype E] (path : X → Finset E) (edges : Fin (Fintype.card E) ≃ E)
    (p : Packed lab D d a) :
    ∃ (Q : Law X) (b : ℕ), Packed lab Q b (run (Fintype.card X,rows lab path edges,a)) ∧
      Q.support ⊆ D.support ∧ Q.support.card ≤ 1 + Fintype.card X + Fintype.card E ∧
      Q.marg = D.marg ∧ Q.miss path = D.miss path := by
  rw [run_eq p (rows_sized _ _ _)]
  exact output_spec path edges p

theorem finish_good (I : Input) (β : ℝ) {D : Law (Fin I.l)}
    (p : Packed (outLab I.l) D d a)
    (aug : ∀ s, 0 < D.p s → Undirected.Augments I.T I.ends s)
    (bound : ∀ j, D.marg j ≤ β * (I.r j : ℝ)) :
    Good I β (finish (I.raw,a)) := by
  have h := run_eq p (rs := []) (by simp [Masks.Sized])
  rw [Fintype.card_fin] at h
  have eq : finish (I.raw,a) = release I.raw a := by
    simp only [finish,release,links_raw,h]
  rw [eq]
  exact release_good I β p aug bound

#print axioms run_time
#print axioms run_spec
#print axioms finish_time
#print axioms finish_good
end WTAP.Frontier.Codec
