module

public import Uniform.Frontier.PieceBound
public import Uniform.Frontier.Rounding

@[expose] public section


/-!
Interface between computed tables, the remaining schedule and visits,
and release. The intermediate machine is given only the rooted data and
the integer table. It returns a packed law in the computed piece order.
-/
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw Turing.MultiTapeTM

abbrev Context := Prepared × ℕ × List Row
abbrev contextEnc := encProd preparedEnc tableEnc

def context (raw : Tape) : Context := (prepare raw,materialize raw)

theorem context_time : ComputableInPolyTime context encBits contextEnc :=
  prepare_time.prod materialize_time

def generate (solve : Context → Tape) (raw : Tape) : Payload :=
  (parents raw,solve (context raw))

def parent (I : Input) (p : Piece I) : Fin I.l := p.1

def SolvedIn (I : Input) (β : ℝ) {X : Type} [Fintype X]
    (lab : Fin (Fintype.card X) ≃ X) (f : X → Fin I.l) (bits : Tape) : Prop :=
  ∃ (D : Law X) (d : ℕ), Packed lab D d bits ∧
    (∀ s, 0 < (D.project f).p s → Undirected.Augments I.T I.ends s) ∧
    (∀ j, (D.project f).marg j ≤ β * (I.r j : ℝ))

theorem terminal_of_solved (I : Input) (β : ℝ) {X : Type} [Fintype X]
    {lab : Fin (Fintype.card X) ≃ X} {f : X → Fin I.l} {bits : Tape} {ps : List ℕ}
    (eq : ps = Codec.parents lab f) (h : SolvedIn I β lab f bits) :
    Terminal I β (ps,bits) := by
  obtain ⟨D,d,p,a,m⟩ := h
  exact ⟨X,inferInstance,lab,f,D,d,eq,p,a,m⟩

theorem generate_time (solve : Context → Tape) (time : ComputableInPolyTime solve contextEnc encBits) :
    ComputableInPolyTime (generate solve) encBits payloadEnc :=
  parents_time.prod (time.comp context_time)

theorem rounding_of_table_solver (β : ℝ) (solve : Context → Tape)
    (time : ComputableInPolyTime solve contextEnc encBits)
    (correct : ∀ I : Input, SolvedIn I β (order I) (parent I) (solve (context I.raw))) :
    ComputableInPolyTime (rounded (generate solve)) encBits encBits ∧
    ∀ I : Input, Good I β (rounded (generate solve) I.raw) :=
  rounding_of_generator β (generate solve) (generate_time solve time)
    (fun I => terminal_of_solved I β (parents_spec I) (correct I))

#print axioms context_time
#print axioms rounding_of_table_solver
end WTAP.Frontier.Trimming
