module

public import Uniform.Frontier.Arms

@[expose] public section


/-!
The maximum rank of a child whose subtree contains both tips is the
birth vertex. Zero is also considered, covering the root and the tree
with no edges. The procedure reads the original binary link endpoints.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time WTAP.Price

def candidate (p : Ends) (c : Tape) (q : Ends) :=
  if c.getD p.1 false && c.getD p.2 false then q.2 else 0

def choices (ds : Edges) (cs : List Tape) (p : Ends) :=
  (List.range ds.length).map fun i => candidate p (cs.getD i []) (ds.getD i (0,0))

def apex (ds : Edges) (cs : List Tape) (p : Ends) :=
  (choices ds cs p).foldl max 0

noncomputable section

theorem candidate_le (I : Input) (l : Fin I.l) (e : Fin I.e) (a : ℕ) :
    candidate (label (I.ends l)) (cutBits I.n (graph I.T) e.val)
      (((tree I).src e).val,((tree I).dst e).val) ≤ a ↔
      (Below (tree I) ((tree I).dst e) (birth I l) → ((tree I).dst e).val ≤ a) := by
  have h : ((cutBits I.n (graph I.T) e.val).getD (I.ends l false).val false &&
      (cutBits I.n (graph I.T) e.val).getD (I.ends l true).val false) = true ↔
      Below (tree I) ((tree I).dst e) (birth I l) := by
    rw [Bool.and_eq_true,shore_spec,shore_spec,birth_spec]
    rfl
  unfold candidate label
  split
  next h' => exact ⟨fun hle _ => hle,fun imp => imp (h.mp h')⟩
  next h' => exact ⟨fun _ hb => (h' (h.mpr hb)).elim,fun _ => Nat.zero_le _⟩

theorem apex_le (I : Input) (l : Fin I.l) (a : ℕ) :
    apex (directed I) (shores I) (label (I.ends l)) ≤ a ↔
      ∀ e, Below (tree I) ((tree I).dst e) (birth I l) → ((tree I).dst e).val ≤ a := by
  let f := fun e : Fin I.e => candidate (label (I.ends l)) (cutBits I.n (graph I.T) e.val)
    (((tree I).src e).val,((tree I).dst e).val)
  have he : choices (directed I) (shores I) (label (I.ends l)) = List.ofFn f := by
    rw [choices,directed,List.length_ofFn]
    apply Codec.tabulate
    intro e
    rw [shores,tab_get,tab_get]
  rw [apex,he]
  change (0 :: List.ofFn f).max (by simp) ≤ a ↔ _
  rw [List.max_le_iff]
  constructor
  · intro h e
    exact (candidate_le I l e a).mp (h (f e) (by simp [List.mem_ofFn]))
  · rintro h b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact Nat.zero_le _
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hb
    exact (candidate_le I l e a).mpr (h e)

theorem apex_spec (I : Input) (l : Fin I.l) :
    apex (directed I) (shores I) (label (I.ends l)) = (birth I l).val := by
  apply Nat.le_antisymm
  · exact (apex_le I l _).mpr fun _ h => h.le
  · have h := (apex_le I l _).mp le_rfl
    have last (v : Vertices I) : v = perm I (root I) ∨ ∃ e, v = (tree I).dst e := by
      cases common_root I v with
      | self => exact .inl rfl
      | down e _ => exact .inr ⟨e,rfl⟩
    rcases last (birth I l) with r|⟨e,r⟩
    · rw [r,root_zero]; exact Nat.zero_le _
    · rw [r]; exact h e (r.symm ▸ Below.self)

#print axioms apex_spec
end
end WTAP.Frontier.Raw
