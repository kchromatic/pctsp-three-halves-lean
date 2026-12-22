module

public import Uniform.Frontier.Segments

@[expose] public section


/-!
Select the first source of a retained segment. An empty segment or an
untrimmed arm uses the original birth vertex, even when it is not zero.
-/
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw Price

def firstOr (xs : List ℕ) (d : ℕ) :=
  if xs.length = 0 then d else xs.foldl min (xs.getD 0 0)

def start (x : Prepared) (l : ℕ) := x.2.1.1.getD l 0

def stage (x : Prepared) (l b : ℕ) (c : Choice) :=
  if c.1 then firstOr (sources x l b c) (start x l) else start x l

theorem le_firstOr (xs : List ℕ) (d k : ℕ) (hne : xs ≠ []) :
    k ≤ firstOr xs d ↔ ∀ z ∈ xs, k ≤ z := by
  rw [firstOr,ite_eq_right (mt List.length_eq_zero_iff.mp hne)]
  change k ≤ (xs.getD 0 0 :: xs).min (by simp) ↔ _
  rw [List.le_min_iff]
  have hm : xs.getD 0 0 ∈ xs := by cases xs <;> simp_all
  exact ⟨fun h z hz => h z (List.mem_cons_of_mem _ hz),fun h z hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h _ hm
    · exact h _ hz⟩

theorem firstOr_eq {α : Type} {n : ℕ} (s : Finset α) (f : α → Fin n)
    (xs : List ℕ) (mem : ∀ a, a ∈ xs ↔ ∃ e ∈ s, (f e).val = a) (d : Fin n) :
    firstOr xs d.val = (if h : s.Nonempty then (s.image f).min' (h.image f) else d).val := by
  split
  next h =>
    obtain ⟨e,he⟩ := h
    have hn := List.ne_nil_of_mem ((mem _).mpr ⟨e,he,rfl⟩)
    apply le_antisymm
    · obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image f) (Finset.Nonempty.image ⟨e,he⟩ f))
      exact (le_firstOr xs d.val _ hn).mp le_rfl _ ((mem _).mpr ⟨u,hu,congrArg Fin.val eq⟩)
    · apply (le_firstOr xs d.val _ hn).mpr
      intro z hz
      obtain ⟨u,hu,rfl⟩ := (mem z).mp hz
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem f hu)
  next h =>
    have : xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
      obtain ⟨u,hu,_⟩ := (mem a).mp ha
      exact h ⟨u,hu⟩
    rw [this]
    rfl

theorem start_eq (I : Input) (l : Fin I.l) :
    start (prepare I.raw) l.val = (birth I l).val := by
  simp only [start,prepare_spec,tab_get,height]

theorem stage_eq (I : Input) (p : (trimData I).Label) (c : Choice) :
    stage (prepare I.raw) p.1.val p.2.val c =
      ((trimData I).stage (tree I).src (birth I) p c).val := by
  rw [stage,start_eq,TrimData.stage]
  split
  · exact firstOr_eq _ _ _ (sources_mem I p c) (birth I p.1)
  · rfl

#print axioms stage_eq
end WTAP.Frontier.Trimming
