module

public import Uniform.Frontier.Breaks

@[expose] public section


/-!
For each piece and each of the four choices compute an edge mask.
The rows use the original edge order. The source labels use the new
rooted order so that a minimum gives the first visit of a nonempty arm.
-/
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw Price

def flag (x : Prepared) (l b : ℕ) (c : Choice) (e : ℕ) : Bool :=
  onArm x l c.2 e && (!c.1 || decide (b ≤ keep x l e))

def segment (x : Prepared) (l b : ℕ) (c : Choice) : Tape :=
  (List.range (edges x)).map (flag x l b c)

def source (x : Prepared) (e : ℕ) := (x.1.2.1.getD e (0,0)).1

def sources (x : Prepared) (l b : ℕ) (c : Choice) :=
  ((List.range (edges x)).filter (flag x l b c)).map (source x)

variable (I : Input) (p : (trimData I).Label) (c : Choice)

theorem flag_iff (e : Fin I.e) :
    flag (prepare I.raw) p.1.val p.2.val c e.val = true ↔ e ∈ (trimData I).segment p c := by
  simp [flag,arm_eq,keep_eq,TrimData.segment,TrimData.seen]

theorem segment_eq : segment (prepare I.raw) p.1.val p.2.val c =
    mask (outLab I.e) ((trimData I).segment p c) := by
  let : DecidableEq (Fin I.e) := fun u v => Classical.propDecidable (u = v)
  rw [segment,edges_eq,mask,ofFn_outLab (fun e => decide (e ∈ (trimData I).segment p c))]
  apply Codec.tabulate
  intro e
  apply Bool.eq_iff_iff.mpr
  rw [flag_iff,decide_eq_true_eq]

theorem source_eq (e : Fin I.e) : source (prepare I.raw) e.val = ((tree I).src e).val := by
  simp only [source,prepare_spec,directed,tab_get]

theorem sources_mem (a : ℕ) :
    a ∈ sources (prepare I.raw) p.1.val p.2.val c ↔
      ∃ e ∈ (trimData I).segment p c, ((tree I).src e).val = a := by
  simp only [sources,edges_eq,List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨i,⟨hi,h⟩,rfl⟩
    exact ⟨⟨i,hi⟩,(flag_iff I p c _).mp h,(source_eq I ⟨i,hi⟩).symm⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨e.val,⟨e.isLt,(flag_iff I p c e).mpr he⟩,source_eq I e⟩

#print axioms segment_eq
#print axioms sources_mem
end WTAP.Frontier.Trimming
