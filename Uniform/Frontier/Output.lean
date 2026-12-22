module

public import Uniform.Frontier.Bridge

@[expose] public section


/-!
Run the compression on the actual input and output formats. For the
final distribution the support-subset property alone transports the
augmentation guarantee. No incidence matrix is needed for that call.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time

def output (l : ℕ) (rs : List Tape) (a : Tape) :=
  serialize (Masks.reduce l rs (read l a))

def links (x : Tape) := count (rest (rest x))
def release (x a : Tape) := output (links x) [] a

theorem links_raw (I : Input) : links I.raw = I.l := by
  simp only [links,Input.raw,List.append_assoc,rest_unary,count_unary]

variable {X E : Type} [Fintype X] {lab : Fin (Fintype.card X) ≃ X}
    {D : Law X} {d : ℕ} {a : Tape}

theorem output_spec [Fintype E] (path : X → Finset E) (edges : Fin (Fintype.card E) ≃ E)
    (p : Packed lab D d a) :
    ∃ (Q : Law X) (b : ℕ), Packed lab Q b (output (Fintype.card X) (rows lab path edges) a) ∧
      Q.support ⊆ D.support ∧ Q.support.card ≤ 1 + Fintype.card X + Fintype.card E ∧
      Q.marg = D.marg ∧ Q.miss path = D.miss path := by
  obtain ⟨v⟩ := read_view p
  let rs := rows lab path edges
  obtain ⟨ht,sub,size,purch,miss⟩ := Masks.reduce_spec _ rs _ v.valid v.width
  obtain ⟨Q,⟨u⟩,inc⟩ := v.reconstruct _ sub ht.dim ht.mass ht.pos
  refine ⟨Q,_,u.packed,inc,?_,?_,?_⟩
  · rw [← u.card]
    simpa only [rs,rows,List.length_ofFn] using size
  · funext x
    obtain ⟨i,rfl⟩ := lab.surjective x
    rw [← u.marg,← v.marg,purch _ i.isLt]
  · funext e
    have mem : incidence lab path e ∈ rs := by
      obtain ⟨j,rfl⟩ := edges.surjective e
      exact List.mem_ofFn.mpr ⟨j,rfl⟩
    rw [← u.miss,← v.miss,miss _ mem]

/-- At the final release one needs only the purchase coordinates. -/
theorem purchases_only (p : Packed lab D d a) :
    ∃ (Q : Law X) (b : ℕ), Packed lab Q b (output (Fintype.card X) [] a) ∧
      Q.support ⊆ D.support ∧ Q.support.card ≤ 1 + Fintype.card X ∧ Q.marg = D.marg := by
  obtain ⟨Q,b,h,sub,size,eq,_⟩ := output_spec (fun _ => ∅) (outLab 0) p
  have empty : rows lab (fun _ => ∅) (outLab 0) = [] :=
    List.eq_nil_of_length_eq_zero (by simp [rows])
  rw [empty] at h
  exact ⟨Q,b,h,sub,by simpa using size,eq⟩

/-- The extra tape must already describe a law of augmentations with the
required bounds. Its support size and the ordering of its rows are arbitrary. -/
theorem release_good (I : Input) (β : ℝ) {D : Law (Fin I.l)}
    (p : Packed (outLab I.l) D d a)
    (aug : ∀ s, 0 < D.p s → Undirected.Augments I.T I.ends s)
    (bound : ∀ j, D.marg j ≤ β * (I.r j : ℝ)) :
    Good I β (release I.raw a) := by
  obtain ⟨Q,b,h,sub,size,eq⟩ := purchases_only p
  rw [Fintype.card_fin] at h size
  rw [release,links_raw]
  refine ⟨Q,b,h,size.trans (Nat.le_add_right _ _),?_,?_⟩
  · intro s hs
    exact aug s (mem_support.mp (sub (mem_support.mpr hs)))
  · rw [eq]
    exact bound

#print axioms output_spec
#print axioms release_good
end WTAP.Frontier.Codec
