module

public import Uniform.Frontier.Materialize

@[expose] public section


/-!
Sharp row count. The full endpoint belongs to the link. At an interior
endpoint, a witnessing edge has strictly positive but incomplete retained
mass. Its capacity is exhausted there and all later links retain zero.
Hence no two interior endpoints have the same witness edge.
-/
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw Finset

section
variable {L E : Type} [Fintype L] (T : TrimData L E) (e : E) {i j : L}

theorem mass_before (h : T.key i < T.key j) :
    T.mass e i + T.earlier e i ≤ T.earlier e j := by
  classical
  let s := univ.filter fun k => T.key k < T.key i
  have hn : i ∉ s := by simp [s]
  have sub : insert i s ⊆ univ.filter (fun k => T.key k < T.key j) := by
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hk with rfl|hs
    · exact h
    · exact ((mem_filter.mp hs).2).trans h
  have bound := sum_le_sum_of_subset (f := T.mass e) sub
  rw [sum_insert hn] at bound
  exact bound

theorem exhausted (hi : 0 < T.keep e i) (hp : T.keep e i ≠ T.weight i)
    (h : T.key i < T.key j) : T.keep e j = 0 := by
  have hm : T.mass e i = T.weight i := by
    rw [TrimData.keep,TrimData.mass] at hi
    rw [TrimData.mass]
    split
    · rfl
    · simp_all
  rw [← hm,TrimData.keep] at hp
  have := mass_before T e h
  rw [TrimData.keep]
  omega

variable [Fintype E]
def charges (p : T.Label) : L ⊕ E → Prop
  | .inl i => p.1 = i ∧ p.2.val = T.weight i
  | .inr e => T.keep e p.1 = p.2.val ∧ p.2.val ≠ T.weight p.1

theorem witness (p : T.Label) : ∃ a, charges T p a := by
  by_cases h : p.2.val = T.weight p.1
  · exact ⟨.inl p.1,rfl,h⟩
  have hp := (mem_filter.mp p.2.property).1
  obtain ⟨e,_,he⟩ := mem_image.mp ((mem_insert.mp hp).resolve_left h)
  exact ⟨.inr e,he,h⟩

theorem no_later {p q : T.Label} (hp : charges T p (.inr e)) (hq : charges T q (.inr e)) :
    ¬ T.key p.1 < T.key q.1 := by
  intro h
  have pos (r : T.Label) : 0 < r.2.val := (mem_filter.mp r.2.property).2
  obtain ⟨he,hne⟩ := hp
  obtain ⟨he',_⟩ := hq
  have := exhausted T e (he.symm ▸ pos p) (he ▸ hne) h
  exact (pos q).ne' (he'.symm.trans this)

theorem label_bound (hk : Function.Injective T.key) :
    Fintype.card T.Label ≤ Fintype.card L + Fintype.card E := by
  choose f hf using witness T
  rw [← Fintype.card_sum]
  apply Fintype.card_le_of_injective f
  intro p q eq
  have h : ∀ a, charges T p a → charges T q a → p.1 = q.1 ∧ p.2.val = q.2.val := by
    rintro (l|e) hp hq
    · exact ⟨hp.1.trans hq.1.symm,hp.2.trans hq.2.symm⟩
    · have h := hk (le_antisymm (le_of_not_gt (no_later T e hq hp))
        (le_of_not_gt (no_later T e hp hq)))
      exact ⟨h,hp.1.symm.trans ((congrArg (T.keep e) h).trans hq.1)⟩
  obtain ⟨h₁,h₂⟩ := h (f q) (eq ▸ hf p) (hf q)
  cases p
  cases q
  simp only at h₁ h₂
  subst_vars
  exact congrArg (Sigma.mk _) (Subtype.ext h₂)
end

theorem rows_bound (I : Input) : (materialize I.raw).2.length ≤ I.l + I.e := by
  rw [materialize_spec]
  simpa only [List.length_ofFn,Fintype.card_fin] using label_bound (trimData I) (key_injective I)

#print axioms rows_bound
end WTAP.Frontier.Trimming
