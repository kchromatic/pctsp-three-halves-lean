module

public import PCTSP.Model

@[expose] public section

/-! A walk is built by individual traversals of named undirected edges.
An open walk maximal in length among those starting anywhere in the support
must close by parity. Rotating it to an unused incidence proves maximality
forces it to exhaust all multiplicities. -/
namespace PCTSP.Model
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable {g : Graph V E} {r s t : V} {W U : Finset V} {n m : E → ℕ}

def unitEdge (e : E) (i : E) : ℕ := if i = e then 1 else 0

def Adj (g : Graph V E) (e : E) (r s : V) : Prop :=
  (g.a e = r ∧ g.b e = s) ∨ (g.a e = s ∧ g.b e = r)

inductive Walk (g : Graph V E) : V → V → Finset V → (E → ℕ) → Prop
  | stay (v : V) : Walk g v v {v} 0
  | step {v u w : V} {e : E} {D : Finset V} {a : E → ℕ} (h : Adj g e v u)
      (tail : Walk g u w D a) : Walk g v w (insert v D) (unitEdge e + a)

theorem Walk.start (a : Walk g r s U m) : r ∈ U := by
  cases a <;> simp

theorem Walk.finish (a : Walk g r s U m) : s ∈ U := by
  induction a with
  | stay => simp
  | step _ _ ih => exact mem_insert_of_mem ih

theorem Walk.append (a : Walk g r s U m) (b : Walk g s t W n) :
    Walk g r t (U ∪ W) (m + n) := by
  induction a with
  | stay => simpa [union_eq_right.mpr (singleton_subset_iff.mpr b.start)] using b
  | step h _ ih => simpa [add_assoc] using Walk.step h (ih b)

theorem Walk.one {e : E} (h : Adj g e r s) : Walk g r s {r,s} (unitEdge e) := by
  simpa using Walk.step h (Walk.stay s)

theorem Walk.rotateAux (a : Walk g r s U m) (b : Walk g s r W n) (ht : t ∈ U) :
    Walk g t t (U ∪ W) (m + n) := by
  induction a generalizing W n with
  | stay =>
    obtain rfl := mem_singleton.mp ht
    simpa [union_eq_right.mpr (singleton_subset_iff.mpr b.start)] using b
  | @step v u w e D k h tail ih =>
    rcases mem_insert.mp ht with hv|ht
    · subst t
      exact (Walk.step h tail).append b
    · have h' := ih (b.append (Walk.one h)) ht
      have hw : D ∪ (W ∪ {v,u}) = insert v D ∪ W := by
        ext i
        simp only [mem_union, mem_insert, mem_singleton]
        have hu := tail.start
        by_cases hi : i = u
        · subst i; simp [hu]
        by_cases hj : i = v
        · subst i; simp
        simp [hi,hj]
      rw [hw] at h'
      convert h' using 1
      ac_rfl

theorem Walk.rotate (a : Walk g r r U m) (ht : t ∈ U) : Walk g t t U m := by
  simpa [union_eq_left.mpr (singleton_subset_iff.mpr a.start)] using a.rotateAux (Walk.stay r) ht

lemma unit_sum (e : E) (H : Finset E) :
    ∑ i ∈ H, unitEdge e i = if e ∈ H then 1 else 0 := by
  simp [unitEdge]

variable [Fintype E]

omit [DecidableEq E] in
lemma adj_cross {e : E} (h : Adj g e r s) (S : Finset V) :
    e ∈ g.cut S ↔ ((r ∈ S ∧ s ∉ S) ∨ (s ∈ S ∧ r ∉ S)) := by
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> simp [Graph.cut,a,b,or_comm]

theorem Walk.parity (a : Walk g r s U m) (S : Finset V) :
    Odd (∑ e ∈ g.cut S, m e) ↔ ((r ∈ S ∧ s ∉ S) ∨ (s ∈ S ∧ r ∉ S)) := by
  induction a with
  | stay => simp [Nat.odd_iff]
  | @step v u w e D k h tail ih =>
    simp only [Pi.add_apply, sum_add_distrib, unit_sum, Nat.odd_iff] at *
    have h' := adj_cross h S
    by_cases hv : v ∈ S <;> by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;>
      simp [hv,hu,hw] at h' ih ⊢ <;> simp [h'] <;> omega

omit [Fintype E] in
theorem Walk.support (a : Walk g r s U m) (e : E) (he : 0 < m e) :
    g.a e ∈ U ∧ g.b e ∈ U := by
  induction a with
  | stay => simp at he
  | @step v u w i D k h tail ih =>
    by_cases hi : e = i
    · subst i; rcases h with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,tail.start]
    · have h' := ih (by simpa [unitEdge,hi] using he)
      exact ⟨mem_insert_of_mem h'.1,mem_insert_of_mem h'.2⟩

omit [Fintype E] in
theorem Walk.visited (a : Walk g r s U m) (hr : r ∈ W)
    (hs : ∀ e, 0 < m e → g.a e ∈ W ∧ g.b e ∈ W) : U ⊆ W := by
  induction a with
  | stay => exact singleton_subset_iff.mpr hr
  | @step v u w e D k h tail ih =>
    have h' := hs e (by simp [unitEdge])
    apply insert_subset hr
    apply ih
    · rcases h with ⟨_,b⟩|⟨b,_⟩
      · exact b ▸ h'.2
      · exact b ▸ h'.1
    · exact fun i hi => hs i (lt_of_lt_of_le hi (Nat.le_add_left _ _))

theorem Walk.cross (a : Walk g r s U m) (S : Finset V) (hr : r ∉ S)
    (v : V) (hv : v ∈ S) (hu : v ∈ U) : 0 < ∑ e ∈ g.cut S, m e := by
  induction a with
  | stay => exact (hr ((mem_singleton.mp hu) ▸ hv)).elim
  | @step p q w e D k h tail ih =>
    rw [show (∑ i ∈ g.cut S, (unitEdge e + k) i) =
        (if e ∈ g.cut S then 1 else 0) + ∑ i ∈ g.cut S, k i by
          simp only [Pi.add_apply, sum_add_distrib, unit_sum]]
    by_cases hq : q ∈ S
    · rw [ite_eq_left ((adj_cross h S).mpr (.inr ⟨hq,hr⟩))]; omega
    · have hv' := (mem_insert.mp hu).resolve_left (fun f => hr (f ▸ hv))
      exact lt_of_lt_of_le (ih hq hv') (Nat.le_add_left _ _)

theorem Walk.tour (a : Walk g r r U m) : Tour g r U m := by
  refine ⟨a.start, a.support, a.cross, fun S => Nat.not_odd_iff_even.mp ?_⟩
  simp [a.parity]

private lemma maximal_trail (d : Tour g r W n) :
    ∃ r' s' U' m', Walk g r' s' U' m' ∧ r' ∈ W ∧ m' ≤ n ∧
      ∀ e, (g.a e = r' ∨ g.b e = r' → m' e = n e) ∧
        ∀ v ∈ U', s' = r' → g.a e = v ∨ g.b e = v → m' e = n e := by
  classical
  let L := (range ((∑ e, n e)+1)).filter fun k =>
    ∃ p q D a, Walk g p q D a ∧ p ∈ W ∧ a ≤ n ∧ (∑ i, a i) = k
  have hn : L.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),r,r,{r},0,Walk.stay r,d.root,
      fun _ => Nat.zero_le _, by simp⟩⟩
  obtain ⟨p,q,D,a,walk,hp,ha,hk⟩ := (mem_filter.mp (max'_mem L hn)).2
  have full : ∀ u v, Walk g u v D a → ∀ e, g.a e = u ∨ g.b e = u → a e = n e := by
    intro u v w e he
    by_contra hne
    obtain ⟨t,ht⟩ : ∃ t, Adj g e t u := by
      rcases he with h|h
      · exact ⟨g.b e, .inr ⟨h,rfl⟩⟩
      · exact ⟨g.a e, .inl ⟨rfl,h⟩⟩
    have hlt : a e < n e := lt_of_le_of_ne (ha e) hne
    have hw : t ∈ W := by
      have hh := d.supp e (by omega)
      rcases ht with ⟨h,_⟩|⟨_,h⟩
      · exact h ▸ hh.1
      · exact h ▸ hh.2
    have hb : unitEdge e + a ≤ n := by
      intro i
      by_cases hi : i = e
      · subst i; simp [unitEdge]; omega
      · simpa [unitEdge,hi] using ha i
    have hm : (∑ i, (unitEdge e + a) i) ∈ L := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (sum_le_sum (fun i _ => hb i))),t,v,
        insert t D,_,Walk.step ht w,hw,hb,rfl⟩
    have hmax := le_max' L _ hm
    simp only [Pi.add_apply,sum_add_distrib,unit_sum,mem_univ,ite_true] at hmax
    omega
  exact ⟨p,q,D,a,walk,hp,ha,fun e =>
    ⟨full p q walk e,fun v hv hq => by subst q; exact full v v (walk.rotate hv) e⟩⟩

theorem Tour.euler (d : Tour g r W n) : Walk g r r W n := by
  obtain ⟨p,q,D,a,walk,hp,ha,hfull⟩ := maximal_trail d
  have pq : q = p := by
    by_contra hne
    have h := (walk.parity {p}).mpr (Or.inl ⟨mem_singleton_self _,by simpa⟩)
    have hsum : ∑ e ∈ g.cut {p}, a e = ∑ e ∈ g.cut {p}, n e := by
      apply sum_congr rfl
      intro e he
      simp only [Graph.cut,mem_filter,mem_singleton] at he
      exact (hfull e).1 (he.2.imp And.left And.left)
    rw [hsum] at h
    exact Nat.not_odd_iff_even.mpr (d.even _) h
  subst q
  have sub := walk.visited hp (fun e he => d.supp e (he.trans_le (ha e)))
  have zero : ∀ e ∈ g.cut D, n e = 0 := by
    intro e he
    have h := (mem_filter.mp he).2
    have heq : a e = n e := by
      rcases h with ⟨h,_⟩|⟨h,_⟩
      · exact (hfull e).2 _ h rfl (.inl rfl)
      · exact (hfull e).2 _ h rfl (.inr rfl)
    by_contra hh
    obtain ⟨h1,h2⟩ := walk.support e (heq.symm ▸ Nat.pos_of_ne_zero hh)
    exact h.elim (fun f => f.2 h2) (fun f => f.2 h1)
  have hr : r ∈ D := by
    by_contra hh
    exact (ne_of_gt (d.conn D hh p walk.start hp)) (sum_eq_zero zero)
  have hD : D = W := by
    refine Subset.antisymm sub ?_
    intro v hv
    by_contra hv'
    apply (ne_of_gt (d.conn (W \ D) (by simp [hr]) v (mem_sdiff.mpr ⟨hv,hv'⟩) hv))
    apply sum_eq_zero
    intro e he
    by_contra hne
    have hs := d.supp e (Nat.pos_of_ne_zero hne)
    simp only [Graph.cut,mem_filter,mem_univ,true_and,mem_sdiff,hs.1,hs.2,not_not] at he
    exact hne (zero e (by simpa [Graph.cut,and_comm,or_comm] using he))
  subst W
  have heq : a = n := by
    funext e
    by_cases hz : n e = 0
    · exact le_antisymm (ha e) (hz ▸ Nat.zero_le _)
    · exact (hfull e).2 _ (d.supp e (Nat.pos_of_ne_zero hz)).1 rfl (.inl rfl)
  subst n
  exact walk.rotate hr

theorem walk_iff_tour : Walk g r r W n ↔ Tour g r W n :=
  ⟨Walk.tour,Tour.euler⟩

omit [DecidableEq E] in
theorem Tour.feasible (d : Tour g r W n) : Feasible g r (counts n) (ind W) := by
  refine ⟨fun e => Nat.cast_nonneg _,fun v => ?_,fun v => ?_,by simp [ind,d.root],?_⟩
  · simp [ind]; split <;> norm_num
  · simp [ind]; split <;> norm_num
  intro S hr v hv
  unfold mass counts
  rw [← Nat.cast_sum]
  by_cases hw : v ∈ W
  · have hh := d.conn S hr v hv hw
    have he := Nat.even_iff.mp (d.even S)
    have h2 : 2 ≤ ∑ e ∈ g.cut S, n e := by omega
    simpa [ind,hw] using (Nat.cast_le (α := ℚ)).mpr h2
  · simp only [ind,ite_eq_right hw,mul_zero]; exact Nat.cast_nonneg _

omit [DecidableEq E] in
theorem lp_value [Fintype V] (c : E → ℚ) (π : V → ℚ) :
    lp c π (ind W) (counts n) = value c π W n := by
  unfold lp value
  congr 1
  apply sum_congr rfl
  intro v _
  by_cases h : v ∈ W <;> simp [ind,h]

end PCTSP.Model
