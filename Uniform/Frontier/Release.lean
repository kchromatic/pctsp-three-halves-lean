module

public import Uniform.Frontier.ProjectTime

@[expose] public section


/-!
The uniform release procedure consumes the instance tape, a list giving
the original link index of each piece in piece order, and the final packed
piece law. Projection and compression require no paths or support oracle.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

abbrev ReleaseArgs := Tape × List ℕ × Tape
abbrev releaseEnc := encProd encBits (encProd (encList encUnary) encBits)

def groups (l : ℕ) (ps : List ℕ) :=
  (List.range l).map fun i => ps.map fun j => decide (i = j)

def collapse (x : ReleaseArgs) :=
  serialize (project (groups (links x.1) x.2.1) (read x.2.1.length x.2.2))

def finalize (x : ReleaseArgs) := finish (x.1,collapse x)

theorem groups_time : ComputableInPolyTime (fun x : ℕ × List ℕ => groups x.1 x.2)
    (encProd encUnary (encList encUnary)) keysEnc := by
  have xs := snd encUnary (encList encUnary)
  have row := mapWithInput (f := fun z : (ℕ × List ℕ) × ℕ => fun j => decide (z.2 = j))
    (xs.comp (fst _ encUnary)) ((fst _ _).snd'.decide_eq' (snd _ _))
  exact listTabulate (g := fun z : ℕ × List ℕ => fun i => z.2.map fun j => decide (i = j))
    (fst _ _) row

theorem collapse_time : ComputableInPolyTime collapse releaseEnc encBits := by
  have x := id' (encIn := releaseEnc)
  have ps := x.snd'.fst'
  have r := groups_time.comp ((links_time.comp x.fst').prod ps)
  have t := read_time.comp (((length_list encUnary).comp ps).prod x.snd'.snd')
  exact serialize_time.comp (project_time.comp (r.prod t))

theorem finalize_time : ComputableInPolyTime finalize releaseEnc encBits :=
  finish_time.comp ((fst _ _).prod collapse_time)

variable {X : Type} [Fintype X] {l : ℕ} {D : Law X} {d : ℕ} {a : Tape}

def parents (lab : Fin (Fintype.card X) ≃ X) (f : X → Fin l) :=
  List.ofFn fun j => (f (lab j)).val

theorem groups_eq (lab : Fin (Fintype.card X) ≃ X) (f : X → Fin l) :
    groups l (parents lab f) = fibers lab (outLab l) f := by
  unfold groups fibers rows
  rw [show List.range l = List.range (Fintype.card (Fin l)) by simp]
  apply tabulate
  intro i
  rw [parents,List.map_ofFn,incidence]
  apply congrArg List.ofFn
  funext j
  simp [outLab,finCongr,Fin.ext_iff]

variable {lab : Fin (Fintype.card X) ≃ X}

theorem collapse_packed (I : WTAP.Time.Input) (f : X → Fin I.l) (p : Packed lab D d a) :
    ∃ b, Packed (outLab I.l) (D.project f) b (collapse (I.raw,parents lab f,a)) := by
  simp only [collapse,links_raw,groups_eq,show (parents lab f).length = Fintype.card X
    by simp [parents]]
  exact project_packed p (outLab I.l) f

/-- The semantic hypotheses are exactly the first two conclusions of
Time.Plan.correct for the projection of the terminal piece law. -/
theorem finalize_good (I : WTAP.Time.Input) (β : ℝ) (f : X → Fin I.l)
    (p : Packed lab D d a)
    (aug : ∀ s, 0 < (D.project f).p s → Undirected.Augments I.T I.ends s)
    (bound : ∀ j, (D.project f).marg j ≤ β * (I.r j : ℝ)) :
    Good I β (finalize (I.raw,parents lab f,a)) := by
  obtain ⟨_,h⟩ := collapse_packed I f p
  exact finish_good I β h aug bound

#print axioms finalize_time
#print axioms finalize_good
end WTAP.Frontier.Codec
