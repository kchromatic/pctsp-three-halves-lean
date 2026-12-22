module

public import PCTSP.NextEvent

@[expose] public section

/-!
The vertex order in the manuscript is now reflected in the growth rule:
for each nonbase component, a left-to-right scan finds the first member
whose budget is not exhausted. Existing growth invariants are preserved.
-/

namespace PCTSP.Growth
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
    {s : Run g Q flag c β}

def eligible (s : Run g Q flag c β) (C : Finset V) (v : V) : Bool :=
  decide (v ∈ C ∧ s.p.spent v < β v)

def payer (s : Run g Q flag c β) (order : List V) (C : Finset V) : Option V :=
  order.find? (eligible s C)

theorem payer_eligible {order : List V} {C : Finset V} {v : V}
    (h : payer s order C = some v) : v ∈ C ∧ s.p.spent v < β v := by
  simpa [eligible] using (List.find?_some h)

theorem payer_first {order : List V} {C : Finset V} {v : V}
    (h : payer s order C = some v) :
    ∃ front back, order = front ++ v :: back ∧
      (∀ u ∈ front, ¬ (u ∈ C ∧ s.p.spent u < β u)) := by
  obtain ⟨_,front,back,eq,hfirst⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨front,back,eq,?_⟩
  intro u hu hn
  have hh := hfirst u hu
  simp [eligible,hn] at hh

def orderedPay (s : Run g Q flag c β) (order : List V) (C : Finset V) (v : V) : ℚ :=
  if C ∈ s.f.P ∧ Disjoint C Q then
    if payer s order C = some v then 1 else 0
  else 0

theorem ordered_rates (s : Run g Q flag c β) (order : List V) (complete : ∀ v, v ∈ order) :
    ∃ d : Rates s, ∀ C v, d.q.pay C v = orderedPay s order C v := by
  classical
  let debit (C : Finset V) := C ∈ s.f.P ∧ Disjoint C Q ∧ ∃ v ∈ C, s.p.spent v < β v
  let act (C : Finset V) := debit C ∨ (C ∈ s.f.P ∧ ¬Disjoint C Q ∧ flag = true)
  let time (C : Finset V) : ℚ := if C ∈ s.f.P then 1 else 0
  let grow (C : Finset V) : ℚ := if act C then 1 else 0
  let pay (C : Finset V) (v : V) : ℚ :=
    if debit C then if payer s order C = some v then 1 else 0 else 0
  have found (C) (h : debit C) : ∃ v, payer s order C = some v := by
    obtain ⟨v,hv,hl⟩ := h.2.2
    cases he : payer s order C with
    | none =>
      have hn := List.find?_eq_none.mp he v (complete v)
      simp [eligible,hv,hl] at hn
    | some w => exact ⟨w,rfl⟩
  have ha (C) (h : act C) : C ∈ s.f.P := h.elim And.left And.left
  have ht (v : V) : (∑ C : Finset V, if v ∈ C then time C else 0) = 1 := by
    obtain ⟨A,hA,hv⟩ := s.f.cover v
    rw [sum_eq_single A]
    · simp [hv,time,hA]
    · intro B _ hn
      by_cases hB : B ∈ s.f.P
      · have hb : v ∉ B := fun h => hn (s.f.unique _ hB _ hA v h hv)
        simp [hb]
      simp [time,hB]
    · simp
  have hshort (C) : grow C ≤ time C := by
    by_cases h : act C
    · simp [grow,h,time,ha C h]
    simp [grow,h,time]
    split <;> norm_num
  have hpaid (C) : (∑ v, pay C v) = if Disjoint C Q then grow C else 0 := by
    by_cases h : debit C
    · obtain ⟨v,hv⟩ := found C h
      simp [pay,h,h.2.1,grow,show act C from Or.inl h,hv,eq_comm]
    by_cases hd : Disjoint C Q
    · have hnot : ¬act C := fun a => a.elim h fun k => k.2.1 hd
      simp [pay,h,hd,grow,hnot]
    simp [pay,h,hd]
  have hpos (C v) : 0 ≤ pay C v := by
    unfold pay
    split_ifs <;> norm_num
  have hs (C v) (hp : pay C v ≠ 0) : v ∈ C ∧ s.p.spent v < β v := by
    by_cases h : debit C
    · have he : payer s order C = some v := by
        by_contra hn
        simp [pay,h,hn] at hp
      exact payer_eligible he
    simp [pay,h] at hp
  have hin (hf : flag = false) (C) (h : ¬Disjoint C Q) : grow C = 0 := by
    have hn : ¬ act C := fun a =>
      a.elim (fun d => h d.2.1) fun k => Bool.false_ne_true (hf.symm.trans k.2.2)
    exact ite_eq_right hn
  let q : Profile Q flag := ⟨time,grow,pay,fun u v => (ht u).trans (ht v).symm,
    fun C => by unfold grow; split <;> norm_num, hshort,hpaid,hpos,
    fun C v h => Classical.byContradiction fun hn => h (hs C v hn).1,hin⟩
  have active (C) (h : act C) : 0 < q.grow C := by simp [q,grow,h]
  have live (C) (hc : C ∈ s.f.P) (hd : Disjoint C Q) (v) (hv : v ∈ C)
      (hl : s.p.spent v < β v) : 0 < q.grow C :=
    active C (.inl ⟨hc,hd,v,hv,hl⟩)
  have bt (C) : q.elapsed C = 0 ∨ q.elapsed C = 1 := by
    change time C = 0 ∨ time C = 1
    unfold time
    split <;> simp
  have bg (C) : q.grow C = 0 ∨ q.grow C = 1 := by
    change grow C = 0 ∨ grow C = 1
    unfold grow
    split <;> simp
  have bp (C v) : q.pay C v = 0 ∨ q.pay C v = 1 := by
    change pay C v = 0 ∨ pay C v = 1
    unfold pay
    split_ifs <;> simp
  refine ⟨⟨q,bt,bg,bp,fun C hn => ite_eq_right hn,fun hf C hc hd => active C (.inr ⟨hc,hd,hf⟩),
    live, ?_, ?_⟩,?_⟩
  · intro C h hd
    have hn : C ∈ s.f.P := by
      by_contra hn
      have hh : q.elapsed C = 0 := ite_eq_right hn
      exact not_lt_of_ge (q.nonneg C) (h.trans_eq hh)
    refine s.exhaust hn fun v hv => (s.budget v).eq_or_lt.elim id fun hl => ?_
    have he : q.grow C = 1 := ite_eq_left (show act C from .inl ⟨hn,hd,v,hv,hl⟩)
    have ht' : q.elapsed C = 1 := ite_eq_left hn
    exact (h.ne (he.trans ht'.symm)).elim
  · intro v h S
    by_contra hn
    exact (hs S v hn).2.ne h

  · intro C v
    change pay C v = orderedPay s order C v
    by_cases h : debit C
    · simp [pay,h,orderedPay,h.1,h.2.1]
    by_cases hc : C ∈ s.f.P ∧ Disjoint C Q
    · have hp : payer s order C ≠ some v := fun hv => h ⟨hc.1,hc.2,v,payer_eligible hv⟩
      simp [pay,h,orderedPay,hc,hp]
    · simp [pay,h,orderedPay,hc]

end PCTSP.Growth


namespace PCTSP.Growth.Next
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
    {s : Run g Q flag c β} {edges : List E} {vertices : List V}

/-- The event order and vertex payer order are both fixed throughout a run. -/
inductive OrderedExecution (edges : List E) (vertices : List V) :
    ℕ → Run g Q flag c β → ℕ → ℕ → Finished g Q flag c β → Prop
  | stop {j : ℕ} {u : Run g Q flag c β} {f : Finished g Q flag c β}
      (trail : Trail j u) (d : Rates u) (a : Table V E) (cur : Current d a)
      (ordered : ∀ C v, d.q.pay C v = orderedPay u vertices C v)
      (done : (select c β a edges vertices).1 = none)
      (endAt : f.elapsed = u.p.elapsed ∧ f.grow = u.p.grow ∧ f.pay = u.p.pay ∧ f.f = u.f) :
      OrderedExecution edges vertices j u 0 (select c β a edges vertices).2 f
  | step {j k n : ℕ} {u z : Run g Q flag c β} {f : Finished g Q flag c β}
      {i : E ⊕ V} {t : ℚ} (trail : Trail j u) (d : Rates u) (a : Table V E)
      (cur : Current d a)
      (ordered : ∀ C v, d.q.pay C v = orderedPay u vertices C v) (pick : (select c β a edges vertices).1 = some (i,t))
      (dec : z.potential < u.potential) (update : ∃ ht : 0 ≤ t, z.p = u.p.add d.q t ht)
      (next : OrderedExecution edges vertices (j+1) z k n f) :
      OrderedExecution edges vertices j u (k+1) ((select c β a edges vertices).2 + n) f

theorem OrderedExecution.erase {j k n : ℕ} {f : Finished g Q flag c β}
    (p : OrderedExecution edges vertices j s k n f) :
    Execution edges vertices j s k n f := by
  induction p with
  | stop trail d a cur _ done endAt => exact .stop trail d a cur done endAt
  | step trail d a cur _ pick dec update _ ih => exact .step trail d a cur pick dec update ih

theorem OrderedExecution.count {j k n : ℕ} {f : Finished g Q flag c β}
    (p : OrderedExecution edges vertices j s k n f) :
    k ≤ s.potential ∧ n = (k+1) * (edges.length + vertices.length) := by
  induction p with
  | stop => simp [work]
  | step _ _ _ _ _ _ _ _ _ ih =>
    rw [work,ih.2]
    exact ⟨by omega,by ring⟩

theorem ordered_execute (edges : List E) (vertices : List V) (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (s : Run g Q flag c β) (j : ℕ) (trail : Trail j s) :
    ∃ k n f, OrderedExecution edges vertices j s k n f := by
  obtain ⟨d,ho⟩ := ordered_rates s vertices cv
  obtain ⟨a,cur⟩ := has_table d
  cases h : (select c β a edges vertices).1 with
  | none =>
    obtain ⟨f,hf⟩ := d.stationary (cur.stop ce cv h).2 conn base
    exact ⟨_,_,f,.stop trail d a cur ho h hf⟩
  | some pair =>
    obtain ⟨i,t⟩ := pair
    obtain ⟨z,hz,pt,update⟩ := cur.progress ce cv h trail
    obtain ⟨k,n,f,p⟩ := ordered_execute edges vertices ce cv conn base z (j+1) pt
    exact ⟨_,_,f,.step trail d a cur ho h hz update p⟩
termination_by s.potential
decreasing_by exact hz

/-- Total number of resource-table inspections through a complete growth,
for arbitrary input orders without repetitions. -/
theorem ordered_full (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ)
    (edges : List E) (vertices : List V) (ne : edges.Nodup) (nv : vertices.Nodup)
    (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (hc : ∀ e, 0 ≤ c e) (hb : ∀ v, 0 ≤ β v) :
    ∃ (s : Run g Q flag c β) (k n : ℕ) (f : Finished g Q flag c β),
      s.p = Profile.empty Q flag ∧ OrderedExecution edges vertices 0 s k n f ∧
      k ≤ 2 * Fintype.card V ∧ n ≤ (2 * Fintype.card V + 1) * (Fintype.card E + Fintype.card V) := by
  obtain ⟨a,ha⟩ := Forest.initial g Q base
  let s : Run g Q flag c β := ⟨a, Profile.empty Q flag, fun _ _ => rfl,
    by simpa [Profile.empty, Profile.spent] using hb,
    by simpa [Profile.empty, Profile.load] using hc, by simp [ha],
    fun _ hl => (lt_irrefl _ hl).elim⟩
  obtain ⟨k,n,f,p⟩ := ordered_execute edges vertices ce cv conn base s 0 (.start s rfl)
  have hk := p.count.1.trans s.count
  refine ⟨s,k,n,f,rfl,p,hk,?_⟩
  have he : edges.toFinset = univ := by ext e; simp [ce]
  have hv : vertices.toFinset = univ := by ext v; simp [cv]
  rw [p.count.2, ← List.toFinset_card_of_nodup ne, ← List.toFinset_card_of_nodup nv,
    he,hv,card_univ,card_univ]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _)


end PCTSP.Growth.Next
