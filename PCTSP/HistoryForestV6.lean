module

public import PCTSP.History

@[expose] public section

/-! Acyclicity of the merger history. The predicate excludes every nonempty
edge subset having even cut degree everywhere. This is equivalent to being
acyclic in the undirected graph with edge labels (and excludes loops and
parallel 2-cycles). It is hereditary under all later scans and pruning. -/
namespace PCTSP.Scan.History
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {Q W : Finset V} {D : Finset E}
    {fam : Finset (Finset V)}

omit [DecidableEq E] in
private theorem cut_none {S : Finset V} {e : E} (h : g.a e ∈ S ↔ g.b e ∈ S) :
    e ∉ g.cut S := by
  intro he
  rcases (mem_filter.mp he).2 with hc | hc
  · exact hc.2 (h.mp hc.1)
  · exact hc.2 (h.mpr hc.1)

/-- Merge edges are never part of a nonempty even subgraph. -/
theorem acyclic (p : History g Q W D fam) :
    ∀ H ⊆ D, (∀ S : Finset V, Even (H ∩ g.cut S).card) → H = ∅ := by
  induction p with
  | start W h =>
    intro H hH _
    exact subset_empty.mp hH
  | @merge A B DA DB ls rs p q dis e cross ih jh =>
    intro H hH hev
    have hA (f : E) (hf : f ∈ DA) : f ∉ g.cut A := by
      obtain ⟨ha,hb⟩ := p.ends f hf
      exact cut_none (iff_of_true ha hb)
    have hB (f : E) (hf : f ∈ DB) : f ∉ g.cut A := by
      obtain ⟨ha,hb⟩ := q.ends f hf
      exact cut_none (iff_of_false (fun h => disjoint_left.mp dis h ha) (fun h => disjoint_left.mp dis h hb))
    have he : e ∈ g.cut A := by
      rcases cross with ⟨ha,hb⟩ | ⟨hb,ha⟩
      · exact mem_filter.mpr ⟨mem_univ _,Or.inl ⟨ha,fun h => disjoint_left.mp dis h hb⟩⟩
      · exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨hb,fun h => disjoint_left.mp dis h ha⟩⟩
    have hn : e ∉ H := by
      intro hh
      have heq : H ∩ g.cut A = {e} := by
        ext f
        simp only [mem_inter,mem_singleton]
        constructor
        · intro hf
          rcases mem_insert.mp (hH hf.1) with rfl | hf'
          · rfl
          rcases mem_union.mp hf' with hl | hr
          · exact (hA _ hl hf.2).elim
          · exact (hB _ hr hf.2).elim
        · rintro rfl
          exact ⟨hh,he⟩
      have hp := hev A
      rw [heq,card_singleton] at hp
      obtain ⟨k,hk⟩ := hp
      omega
    have hs : H ⊆ DA ∪ DB := fun f hf => (mem_insert.mp (hH hf)).resolve_left (fun h => hn (h ▸ hf))
    have separate (C C' : Finset V) (D1 D2 : Finset E) (hc : Disjoint C C')
        (h1 : ∀ f ∈ D1, g.a f ∈ C ∧ g.b f ∈ C)
        (h2 : ∀ f ∈ D2, g.a f ∈ C' ∧ g.b f ∈ C')
        (hs : H ⊆ D1 ∪ D2) (S : Finset V) :
        (H ∩ D1) ∩ g.cut S = H ∩ g.cut (S ∩ C) := by
      ext f
      by_cases hh : f ∈ H
      · rcases mem_union.mp (hs hh) with hl | hr
        · obtain ⟨ha,hb⟩ := h1 _ hl
          simp [hh,hl,Graph.cut,ha,hb]
        · obtain ⟨ha,hb⟩ := h2 _ hr
          have hna : g.a f ∉ C := fun h => disjoint_left.mp hc h ha
          have hnb : g.b f ∉ C := fun h => disjoint_left.mp hc h hb
          have hn1 : f ∉ D1 := fun h => hna (h1 _ h).1
          simp [hh,hn1,Graph.cut,hna,hnb]
      · simp [hh]
    have hl := ih (H ∩ DA) inter_subset_right (fun S => by rw [separate A B DA DB dis p.ends q.ends hs S]; exact hev _)
    have hr := jh (H ∩ DB) inter_subset_right (fun S => by
      rw [separate B A DB DA dis.symm q.ends p.ends (by rwa [union_comm]) S]; exact hev _)
    apply eq_empty_of_forall_notMem
    intro f hf
    rcases mem_union.mp (hs hf) with ha | hb
    · have h := mem_inter.mpr ⟨hf,ha⟩
      rw [hl] at h
      exact notMem_empty _ h
    · have h := mem_inter.mpr ⟨hf,hb⟩
      rw [hr] at h
      exact notMem_empty _ h

end PCTSP.Scan.History
