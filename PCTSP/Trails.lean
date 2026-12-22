module

public import PCTSP.Walk
public import PCTSP.Joins

@[expose] public section

/-! # Extracting walks between terminals

Work with multiplicities while following edges. At the end we can
cancel even numbers of copies. Conversely, extracting a walk never
uses more than the given multiplicities; with a join as input, each
extracted walk is therefore a trail.
-/
namespace PCTSP.Matching
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
  {g : Graph V E} {T A W : Finset V} {H J : Finset E}
  {l : E → ℚ} {m n r : E → ℕ} {u v : V}

def Parity (g : Graph V E) (T : Finset V) (m : E → ℕ) : Prop :=
  ∀ S, (∑ e ∈ g.cut S, m e) % 2 = (T ∩ S).card % 2

def Supported (H : Finset E) (m : E → ℕ) : Prop := ∀ e, 0 < m e → e ∈ H

def bits (J : Finset E) (e : E) : ℕ := if e ∈ J then 1 else 0

def cancel (m : E → ℕ) : Finset E := univ.filter fun e => m e % 2 = 1

omit [Fintype E] in
lemma bits_support (hs : J ⊆ H) : Supported H (bits J) := by
  intro e he
  by_cases h : e ∈ J
  · exact hs h
  · simp [bits,h] at he

omit [Fintype E] in
lemma bits_ind (J : Finset E) : counts (bits J) = ind J := by
  ext e
  by_cases h : e ∈ J <;> simp [counts,bits,ind,h]

omit [Fintype E] in
private lemma bits_sum (J X : Finset E) : ∑ e ∈ X, bits J e = (J ∩ X).card := by
  simp [bits,Finset.sum_boole,inter_comm]

lemma bits_parity (h : Join g T J) : Parity g T (bits J) := by
  intro S
  rw [bits_sum,h S]

lemma cancel_join (h : Parity g T m) : Join g T (cancel m) := by
  have hc (X : Finset E) : (∑ e ∈ X, bits (cancel m) e) % 2 = (∑ e ∈ X, m e) % 2 := by
    induction X using Finset.induction_on with
    | empty => rfl
    | @insert e X he ih =>
      have heq : bits (cancel m) e = m e % 2 := by
        simp [bits,cancel]
        split <;> omega
      rw [sum_insert he,sum_insert he,heq]
      omega
  intro S
  rw [← bits_sum,hc,h S]

omit [DecidableEq E] in
lemma cancel_subset (h : Supported H m) : cancel m ⊆ H := by
  intro e he
  have hh := (mem_filter.mp he).2
  exact h e (by omega)

lemma cancel_le (hl : ∀ e, 0 ≤ l e) (m : E → ℕ) :
    cost l (ind (cancel m)) ≤ cost l (counts m) := by
  refine sum_le_sum ?_
  intro e _
  refine mul_le_mul_of_nonneg_left ?_ (hl e)
  by_cases h : e ∈ cancel m
  · have hh := (mem_filter.mp h).2
    have hh' : 1 ≤ m e := by omega
    simpa [counts,ind,h] using (show (1 : ℚ) ≤ (m e : ℚ) by exact_mod_cast hh')
  · simp [counts,ind,h]

omit [Fintype E] in
private theorem count_insert (S : Finset V) (hu : u ∉ T) :
    (insert u T ∩ S).card = (T ∩ S).card + if u ∈ S then 1 else 0 := by
  by_cases h : u ∈ S
  · have hi : insert u T ∩ S = insert u (T ∩ S) := by
      ext w
      by_cases hw : w = u <;> simp [hw,h]
    rw [hi,card_insert_of_notMem (by simp [hu]),ite_eq_left h]
  · have hi : insert u T ∩ S = T ∩ S := by
      ext w
      by_cases hw : w = u <;> simp [hw,h]
    rw [hi,ite_eq_right h,add_zero]

theorem pair_walk (w : Walk g u v W n) (hu : u ∉ insert v T) (hv : v ∉ T) :
    Parity g (insert u (insert v T)) (n + r) ↔ Parity g T r := by
  unfold Parity
  apply forall_congr'
  intro S
  simp only [Pi.add_apply, sum_add_distrib, count_insert S hu, count_insert S hv]
  have hw := w.parity S
  rw [Nat.odd_iff] at hw
  by_cases a : u ∈ S <;> by_cases b : v ∈ S <;> simp [a,b] at hw ⊢ <;> omega

private theorem next_walk (w : Walk g u v W n) (hu : u ∉ T) (hv : v ∉ T) :
    Parity g (insert u T) (n + r) ↔ Parity g (insert v T) r := by
  unfold Parity
  apply forall_congr'
  intro S
  simp only [Pi.add_apply, sum_add_distrib, count_insert S hu, count_insert S hv]
  have hw := w.parity S
  rw [Nat.odd_iff] at hw
  by_cases a : u ∈ S <;> by_cases b : v ∈ S <;> simp [a,b] at hw ⊢ <;> omega

omit [DecidableEq E] in
private theorem incidence (hu : u ∉ T) (h : Parity g (insert u T) m) :
    ∃ e v, Adj g e u v ∧ 0 < m e := by
  have hi := h {u}
  rw [count_insert _ hu,disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hu)] at hi
  simp at hi
  have hp : ∃ e ∈ g.cut {u}, 0 < m e := by
    by_contra hn
    push_neg at hn
    have hzero := sum_eq_zero (s := g.cut {u}) (f := m) (fun e he => Nat.eq_zero_of_le_zero (hn e he))
    rw [hzero] at hi
    contradiction
  obtain ⟨e,he,hm⟩ := hp
  rcases (mem_filter.mp he).2 with hh|hh
  · exact ⟨e,g.b e,Or.inl ⟨mem_singleton.mp hh.1,rfl⟩,hm⟩
  · exact ⟨e,g.a e,Or.inr ⟨rfl,mem_singleton.mp hh.1⟩,hm⟩

/-- Starting at a terminal, extract a trail as far as the first other
terminal. The residual multiplicities have exactly the remaining parity. -/
theorem peel (hu : u ∉ T) (h : Parity g (insert u T) m) :
    ∃ v ∈ T, ∃ W n r, Walk g u v W n ∧ Parity g (T.erase v) r ∧ m = n + r := by
  suffices ∀ k : ℕ, ∀ (u : V) (m : E → ℕ), u ∉ T → Parity g (insert u T) m →
      (∑ e, m e) ≤ k →
      ∃ v ∈ T, ∃ W n r, Walk g u v W n ∧ Parity g (T.erase v) r ∧ m = n + r
      from this _ u m hu h le_rfl
  intro k
  induction k with
  | zero =>
    intro a b ha hb hk
    obtain ⟨e,_,_,hp⟩ := incidence ha hb
    have : b e ≤ ∑ e, b e := single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ e)
    omega
  | succ k ih =>
    intro a b ha hb hk
    obtain ⟨e,v,hav,hpos⟩ := incidence ha hb
    let r := b - unitEdge e
    have he : b = unitEdge e + r := by
      funext i
      simp only [r,Pi.add_apply,Pi.sub_apply,unitEdge]
      by_cases h : i = e
      · subst i
        simp
        omega
      · simp [h]
    rw [he] at hb hk ⊢
    have w := Walk.one hav
    by_cases hv : v ∈ T
    · have hpar : Parity g (T.erase v) r := by
        apply (pair_walk w (by rw [insert_erase hv]; exact ha) (notMem_erase v T)).mp
        rw [insert_erase hv]
        exact hb
      exact ⟨v,hv,_,_,_,w,hpar,rfl⟩
    · have hp := (next_walk w ha hv (r := r)).mp hb
      simp only [Pi.add_apply,sum_add_distrib,unit_sum,mem_univ,ite_true] at hk
      obtain ⟨t,ht,W,n,s,hw,hpar,hm⟩ := ih v r hv hp (by omega)
      exact ⟨t,ht,_,_,_,Walk.step hav hw,hpar,by rw [hm,add_assoc]⟩

end PCTSP.Matching
