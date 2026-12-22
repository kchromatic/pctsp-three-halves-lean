module

public import PCTSP.OrderedRatesV6
public import PCTSP.FamilySize
public import PCTSP.GrowthBits

@[expose] public section

/-!
The accounting representation uses functions on all vertex subsets, but
only the linear-size family of growth sets and the current partition are
needed to calculate the next resource table. This file gives a sparse
builder and counts its term inspections separately from the event scan.
The count concerns table construction with cached profile/rate lookups,
not an implementation of data structure updates.
-/
namespace PCTSP.Growth.Next
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
    {s : Run g Q flag c β}

def crosses (g : Graph V E) (C : Finset V) (e : E) : Bool :=
  decide ((g.a e ∈ C ∧ g.b e ∉ C) ∨ (g.b e ∈ C ∧ g.a e ∉ C))

omit [Fintype V] [DecidableEq E] in
theorem crosses_spec (g : Graph V E) (C : Finset V) (e : E) :
    crosses g C e = true ↔ e ∈ g.cut C := by simp [crosses,Graph.cut]

omit [Fintype V] [DecidableEq E] in
theorem crosses_eq (g : Graph V E) (C : Finset V) (e : E) :
    (crosses g C e = true) = (e ∈ g.cut C) := propext (crosses_spec g C e)

def sparseSpent (s : Run g Q flag c β) (v : V) : ℚ := ∑ C ∈ s.f.fam, s.p.pay C v

theorem sparseSpent_eq (s : Run g Q flag c β) : sparseSpent s = s.p.spent :=
  funext s.spent_fam

theorem payer_from_sparse (s : Run g Q flag c β) (order : List V) (C : Finset V) :
    payer s order C = order.find? (fun v => decide (v ∈ C ∧ sparseSpent s v < β v)) := by
  rw [sparseSpent_eq]
  rfl

/-- Only recorded growth sets and current parts are visited, with cut
membership tested directly by the two endpoints. -/
def sparseTable (d : Rates s) : Table V E where
  separated e := decide (s.f.P.filter (fun C => crosses g C e)).Nonempty
  load e := ∑ C ∈ s.f.fam, if crosses g C e then s.p.grow C else 0
  edgeRate e := ∑ C ∈ s.f.P, if crosses g C e then d.q.grow C else 0
  spent v := sparseSpent s v
  payRate v := ∑ C ∈ s.f.P, d.q.pay C v

theorem sparse_current (d : Rates s) : Current d (sparseTable d) := by
  refine ⟨?_,?_,?_,fun v => s.spent_fam v,?_⟩
  · intro e
    simp [sparseTable,Finset.filter_nonempty_iff,crosses_eq]
  · intro e
    simp only [sparseTable,crosses_eq]
    exact s.load_fam e
  · intro e
    simp only [sparseTable,crosses_eq]
    unfold Profile.load
    refine sum_subset (subset_univ _) ?_
    intro C _ hn
    simp [d.q.no_time C (d.support C hn)]
  · intro v
    unfold sparseTable Profile.spent
    refine sum_subset (subset_univ _) ?_
    intro C _ hn
    exact d.q.no_pay C (d.q.no_time C (d.support C hn)) v

/-- If each row of each of the five tables is materialized once, the
number of inspected component records in their sums or filters is
m·|fam| + n·|fam| + 2m·|P| + n·|P|. -/
def tableTerms (s : Run g Q flag c β) : ℕ :=
  (Fintype.card E+Fintype.card V) * (s.f.fam.card + s.f.P.card) +
    Fintype.card E * s.f.P.card

def tableCeiling (V E : Type) [Fintype V] [Fintype E] : ℕ :=
  (Fintype.card E+Fintype.card V) * (2*Fintype.card V) +
    Fintype.card E * Fintype.card V

theorem tableTerms_bound (s : Run g Q flag c β) : tableTerms s ≤ tableCeiling V E :=
  Nat.add_le_add (Nat.mul_le_mul_left _ s.f.sizes.1)
    (Nat.mul_le_mul_left _ s.f.count)

variable {edges : List E} {vertices : List V}

/-- The accounting of sparse component-term inspections and event-row
inspections throughout a run following the specified vertex ordering. -/
inductive SparseExecution (edges : List E) (vertices : List V) :
    ℕ → Run g Q flag c β → ℕ → ℕ → Finished g Q flag c β → Prop
  | stop {j : ℕ} {u : Run g Q flag c β} {f : Finished g Q flag c β}
      (trail : Trail j u) (d : Rates u)
      (ordered : ∀ C v, d.q.pay C v = orderedPay u vertices C v)
      (done : (select c β (sparseTable d) edges vertices).1 = none)
      (endAt : f.elapsed = u.p.elapsed ∧ f.grow = u.p.grow ∧ f.pay = u.p.pay ∧ f.f = u.f) :
      SparseExecution edges vertices j u 0
        ((select c β (sparseTable d) edges vertices).2 + tableTerms u) f
  | step {j k n : ℕ} {u z : Run g Q flag c β} {f : Finished g Q flag c β}
      {i : E ⊕ V} {t : ℚ} (trail : Trail j u) (d : Rates u)
      (ordered : ∀ C v, d.q.pay C v = orderedPay u vertices C v)
      (pick : (select c β (sparseTable d) edges vertices).1 = some (i,t))
      (dec : z.potential < u.potential) (update : ∃ ht : 0 ≤ t, z.p = u.p.add d.q t ht)
      (next : SparseExecution edges vertices (j+1) z k n f) :
      SparseExecution edges vertices j u (k+1)
        ((select c β (sparseTable d) edges vertices).2 + tableTerms u + n) f

theorem SparseExecution.count {j k n : ℕ} {f : Finished g Q flag c β}
    (p : SparseExecution edges vertices j s k n f) :
    k ≤ s.potential ∧ n ≤ (k+1)*(edges.length+vertices.length+tableCeiling V E) := by
  induction p with
  | stop trail d ho done endAt =>
    simp only [work,zero_add,one_mul]
    exact ⟨Nat.zero_le _,Nat.add_le_add_left (tableTerms_bound _) _⟩
  | @step j k n u z f i t trail d ho pick dec update next ih =>
    rw [work]
    refine ⟨by omega,?_⟩
    exact (Nat.add_le_add (Nat.add_le_add_left (tableTerms_bound u) _) ih.2).trans_eq (by ring)

theorem sparse_execute (edges : List E) (vertices : List V) (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (s : Run g Q flag c β) (j : ℕ) (trail : Trail j s) :
    ∃ k n f, SparseExecution edges vertices j s k n f := by
  obtain ⟨d,ho⟩ := ordered_rates s vertices cv
  let a := sparseTable d
  have cur : Current d a := sparse_current d
  cases h : (select c β a edges vertices).1 with
  | none =>
    obtain ⟨f,hf⟩ := d.stationary (cur.stop ce cv h).2 conn base
    exact ⟨_,_,f,.stop trail d ho h hf⟩
  | some pair =>
    obtain ⟨i,t⟩ := pair
    obtain ⟨z,hz,pt,update⟩ := cur.progress ce cv h trail
    obtain ⟨k,n,f,p⟩ := sparse_execute edges vertices ce cv conn base z (j+1) pt
    exact ⟨_,_,f,.step trail d ho h hz update p⟩
termination_by s.potential
decreasing_by exact hz

/-- A polynomial bound on the counted resource/term inspections, before
data structure update costs and exact-arithmetic bit costs are charged. -/
theorem sparse_full (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ)
    (edges : List E) (vertices : List V) (ne : edges.Nodup) (nv : vertices.Nodup)
    (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (hc : ∀ e, 0 ≤ c e) (hb : ∀ v, 0 ≤ β v) :
    ∃ (s : Run g Q flag c β) (k n : ℕ) (f : Finished g Q flag c β),
      s.p = Profile.empty Q flag ∧ SparseExecution edges vertices 0 s k n f ∧
      k ≤ 2 * Fintype.card V ∧ n ≤ (2*Fintype.card V+1) *
        (Fintype.card E+Fintype.card V+tableCeiling V E) := by
  obtain ⟨a,ha⟩ := Forest.initial g Q base
  let s : Run g Q flag c β := ⟨a, Profile.empty Q flag, fun _ _ => rfl,
    by simpa [Profile.empty, Profile.spent] using hb,
    by simpa [Profile.empty, Profile.load] using hc, by simp [ha],
    fun _ hl => (lt_irrefl _ hl).elim⟩
  obtain ⟨k,n,f,p⟩ := sparse_execute edges vertices ce cv conn base s 0 (.start s rfl)
  have hk := p.count.1.trans s.count
  refine ⟨s,k,n,f,rfl,p,hk,?_⟩
  have he : edges.toFinset = univ := by ext e; simp [ce]
  have hv : vertices.toFinset = univ := by ext v; simp [cv]
  have hcount := p.count.2
  rw [← List.toFinset_card_of_nodup ne, ← List.toFinset_card_of_nodup nv,
    he,hv,card_univ,card_univ] at hcount
  exact hcount.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _))

/-- The state at the final resource query carries exactly the trail of
the executed prefix plus the k decreasing event transitions. -/
theorem SparseExecution.final_trail {j k n : ℕ} {f : Finished g Q flag c β}
    (p : SparseExecution edges vertices j s k n f) :
    ∃ z : Run g Q flag c β, Trail (j+k) z ∧
      f.elapsed = z.p.elapsed ∧ f.grow = z.p.grow ∧ f.pay = z.p.pay ∧ f.f = z.f := by
  induction p with
  | stop trail d ho done endAt =>
    exact ⟨_,by simpa using trail,endAt⟩
  | @step j k n u z f i t trail d ho pick dec update next ih =>
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih

/-- Count bound for one ordered sparse growth, together with the bit
bound on all final profile and resource coordinates. Each earlier query
also has a Trail witness by construction, so Trail.bits applies at that
query with the same uniform bound. -/
theorem sparse_full_bits {b : ℕ} (g : Graph V E) (Q : Finset V) (flag : Bool)
    (c : E → ℚ) (β : V → ℚ)
    (edges : List E) (vertices : List V) (ne : edges.Nodup) (nv : vertices.Nodup)
    (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (hc : ∀ e, 0 ≤ c e) (hb : ∀ v, 0 ≤ β v)
    (hcbit : ∀ e, InputBits b (c e)) (hbbit : ∀ v, InputBits b (β v)) :
    let L := 4 * Fintype.card V + 1 + b + b * (Fintype.card E + Fintype.card V)
    ∃ (s : Run g Q flag c β) (k n : ℕ) (f : Finished g Q flag c β) (z : Run g Q flag c β),
      s.p = Profile.empty Q flag ∧ SparseExecution edges vertices 0 s k n f ∧
      k ≤ 2*Fintype.card V ∧ n ≤ (2*Fintype.card V+1) *
        (Fintype.card E+Fintype.card V+tableCeiling V E) ∧
      Trail k z ∧ f.elapsed = z.p.elapsed ∧ f.grow = z.p.grow ∧ f.pay = z.p.pay ∧ f.f = z.f ∧
      (∀ C, Fits L (f.elapsed C) ∧ Fits L (f.grow C) ∧ ∀ v, Fits L (f.pay C v)) ∧
      (∀ e, Fits L (z.p.load g e)) ∧ ∀ v, Fits L (z.p.spent v) := by
  obtain ⟨s,k,n,f,h0,run,hk,hn⟩ := sparse_full g Q flag c β edges vertices ne nv ce cv conn base hc hb
  obtain ⟨z,tr,h1,h2,h3,h4⟩ := run.final_trail
  have tr' : Trail k z := by simpa using tr
  obtain ⟨hp,hl,hb'⟩ := tr'.bits hcbit hbbit
  exact ⟨s,k,n,f,z,h0,run,hk,hn,tr',h1,h2,h3,h4,by rw [h1,h2,h3]; exact hp,hl,hb'⟩

end PCTSP.Growth.Next
