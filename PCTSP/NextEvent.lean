module

public import PCTSP.GrowthBounds

@[expose] public section

/-!
Executable event selection for §3.1. The input is the table of current
component, rate and resource data. The work counter charges one inspection
per edge or vertex, assuming a table lookup. Each row uses a bounded number
of rational operations. Rebuilding the table is separate from this count.
The supplied edge and vertex lists specify the tie order.
-/
namespace PCTSP.Growth.Next
open Finset
variable {V E : Type}

/-- Entries of a resource table maintained between growth events.
A separated tight edge merges immediately, even at rate zero. -/
structure Table (V E : Type) where
  separated : E → Bool
  load : E → ℚ
  edgeRate : E → ℚ
  spent : V → ℚ
  payRate : V → ℚ

def candidate (c : E → ℚ) (β : V → ℚ) (a : Table V E) : E ⊕ V → Option ℚ
  | .inl e => if a.separated e = true ∧ a.load e = c e then some 0
    else if 0 < a.edgeRate e then some ((c e - a.load e) / a.edgeRate e) else none
  | .inr v => if 0 < a.payRate v then some ((β v - a.spent v) / a.payRate v) else none

/-- Left-biased minimum, with an explicit row inspection count. -/
def scan {A : Type} (time : A → Option ℚ) : List A → Option (A × ℚ) × ℕ
  | [] => (none,0)
  | j :: js =>
    let z := scan time js
    let best := match time j, z.1 with
      | none, x => x
      | some t, none => some (j,t)
      | some t, some (k,u) => if t ≤ u then some (j,t) else some (k,u)
    (best,z.2+1)

def order (edges : List E) (vertices : List V) : List (E ⊕ V) :=
  edges.map Sum.inl ++ vertices.map Sum.inr

def select (c : E → ℚ) (β : V → ℚ) (a : Table V E) (edges : List E) (vertices : List V) :=
  scan (candidate c β a) (order edges vertices)

section
variable {A : Type} (time : A → Option ℚ) (js : List A)

theorem visits : (scan time js).2 = js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => simpa only [scan,List.length_cons] using congrArg (· + 1) ih

theorem none_iff : (scan time js).1 = none ↔ ∀ i ∈ js, time i = none := by
  induction js with
  | nil => simp [scan]
  | cons j js ih =>
    rw [List.forall_mem_cons,← ih]
    cases h : time j <;> cases k : (scan time js).1 <;> simp [scan,h,k]
    split <;> simp

/-- Minimality plus the exact tie convention: any earlier available
candidate has strictly larger event time. -/
theorem first_min {i : A} {t : ℚ} (h : (scan time js).1 = some (i,t)) :
    time i = some t ∧ (∀ j ∈ js, ∀ u, time j = some u → t ≤ u) ∧
    ∃ front back, js = front ++ i :: back ∧
      ∀ j ∈ front, ∀ u, time j = some u → t < u := by
  induction js generalizing i t with
  | nil => simp [scan] at h
  | cons j js ih =>
    cases ht : time j with
    | none =>
      simp only [scan,ht] at h
      obtain ⟨hit,least,front,back,eq,early⟩ := ih h
      refine ⟨hit,?_,j::front,back,by simp [eq],?_⟩
      · exact List.forall_mem_cons.mpr ⟨by simp [ht],least⟩
      exact List.forall_mem_cons.mpr ⟨by simp [ht],early⟩
    | some v =>
      cases hh : (scan time js).1 with
      | none =>
        simp only [scan,ht,hh,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨ht,?_,[],js,rfl,by simp⟩
        refine List.forall_mem_cons.mpr ⟨?_,?_⟩
        · intro u hu
          exact (Option.some.inj (ht.symm.trans hu)).le
        intro k hk u hu
        rw [(none_iff time js).mp hh k hk] at hu
        contradiction
      | some y =>
        obtain ⟨k,u⟩ := y
        obtain ⟨hit,least,front,back,eq,early⟩ := ih hh
        by_cases hv : v ≤ u
        · simp only [scan,ht,hh,ite_eq_left hv,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          refine ⟨ht,?_,[],js,rfl,by simp⟩
          refine List.forall_mem_cons.mpr ⟨?_,fun a ha w hw => hv.trans (least a ha w hw)⟩
          intro w hw
          exact (Option.some.inj (ht.symm.trans hw)).le
        · simp only [scan,ht,hh,ite_eq_right hv,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          have he : ∀ w, time j = some w → u < w := by
            intro w hw
            rw [← Option.some.inj (ht.symm.trans hw)]
            exact lt_of_not_ge hv
          exact ⟨hit,List.forall_mem_cons.mpr ⟨fun w hw => (he w hw).le,least⟩,
            j::front,back,by simp [eq],List.forall_mem_cons.mpr ⟨he,early⟩⟩

end

theorem work (c : E → ℚ) (β : V → ℚ) (a : Table V E) (edges : List E) (vertices : List V) :
    (select c β a edges vertices).2 = edges.length + vertices.length := by
  rw [select,visits]
  simp [order]

theorem work_full [Fintype V] [Fintype E] (c : E → ℚ) (β : V → ℚ) (a : Table V E)
    (edges : List E) (vertices : List V) (ne : edges.Nodup) (nv : vertices.Nodup)
    (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices) :
    (select c β a edges vertices).2 = Fintype.card E + Fintype.card V := by
  classical
  have he : edges.toFinset = univ := by ext e; simp [ce]
  have hv : vertices.toFinset = univ := by ext v; simp [cv]
  rw [work, ← List.toFinset_card_of_nodup ne, ← List.toFinset_card_of_nodup nv,
    he,hv,card_univ,card_univ]


variable [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
    {s : Run g Q flag c β} {d : Rates s}
    {edges : List E} {vertices : List V} {a : Table V E}

/-- Specification of a table, independent of how its entries are maintained. -/
structure Current (d : Rates s) (a : Table V E) : Prop where
  sep : ∀ e, a.separated e = true ↔ ∃ A ∈ s.f.P, e ∈ g.cut A
  load : ∀ e, a.load e = s.p.load g e
  edge : ∀ e, a.edgeRate e = d.q.load g e
  spent : ∀ v, a.spent v = s.p.spent v
  pay : ∀ v, a.payRate v = d.q.spent v

theorem has_table (d : Rates s) : ∃ a : Table V E, Current d a := by
  let a : Table V E :=
    ⟨fun e => decide (∃ A ∈ s.f.P, e ∈ g.cut A),s.p.load g,d.q.load g,s.p.spent,d.q.spent⟩
  exact ⟨a,fun e => by simp [a],fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def Tight (s : Run g Q flag c β) (e : E) :=
  (∃ A ∈ s.f.P, e ∈ g.cut A) ∧ c e = s.p.load g e

def Binding (d : Rates s) (t : ℚ) : E ⊕ V → Prop
  | .inl e => 0 < d.q.load g e ∧ s.p.load g e + t * d.q.load g e = c e
  | .inr v => 0 < d.q.spent v ∧ s.p.spent v + t * d.q.spent v = β v

def Admissible (d : Rates s) (t : ℚ) :=
  (∀ v, s.p.spent v + t * d.q.spent v ≤ β v) ∧
  ∀ e, s.p.load g e + t * d.q.load g e ≤ c e

def Trigger (d : Rates s) (t : ℚ) (i : E ⊕ V) : Prop :=
  (t = 0 ∧ ∃ e, i = .inl e ∧ Tight s e) ∨ (0 < t ∧ Binding d t i)

namespace Current
variable (h : Current d a)
include h

theorem edge_tight (e : E) (he : Tight s e) :
    candidate c β a (.inl e) = some 0 := by
  simp [candidate,h.sep,he.1,h.load,he.2]

theorem edge_moving (e : E) (he : 0 < d.q.load g e) :
    candidate c β a (.inl e) =
      some ((c e - s.p.load g e) / d.q.load g e) := by
  by_cases hz : c e = s.p.load g e
  · rw [h.edge_tight e ⟨d.cross he,hz⟩,hz,sub_self,zero_div]
  have hn := Ne.symm hz
  simp [candidate,h.load,h.edge,hn,he]

theorem vertex_moving (v : V) (hv : 0 < d.q.spent v) :
    candidate c β a (.inr v) =
      some ((β v - s.p.spent v) / d.q.spent v) := by
  simp [candidate,h.spent,h.pay,hv]

theorem trigger (i : E ⊕ V) (t : ℚ) (ht : candidate c β a i = some t) : Trigger d t i := by
  cases i with
  | inl e =>
    by_cases tight : Tight s e
    · exact .inl ⟨Option.some.inj (ht.symm.trans (h.edge_tight e tight)),e,rfl,tight⟩
    have hm : 0 < d.q.load g e := by
      by_contra hn
      simp only [candidate,h.load,h.edge,h.sep,ite_eq_right hn] at ht
      split at ht
      · rename_i h'
        exact tight ⟨h'.1,h'.2.symm⟩
      contradiction
    have hs : s.p.load g e < c e :=
      lt_of_le_of_ne (s.load e) fun he => tight ⟨d.cross hm,he.symm⟩
    have he := Option.some.inj (ht.symm.trans (h.edge_moving e hm))
    rw [he]
    exact .inr ⟨div_pos (sub_pos.mpr hs) hm, hm,by rw [div_mul_cancel₀ _ hm.ne'];ring⟩
  | inr v =>
    have hm : 0 < d.q.spent v := by
      by_contra hn
      simp [candidate,h.pay,hn] at ht
    have hs : s.p.spent v < β v := lt_of_le_of_ne (s.budget v) fun he =>
      hm.ne' (sum_eq_zero fun C _ => d.save v he C)
    have he := Option.some.inj (ht.symm.trans (h.vertex_moving v hm))
    rw [he]
    exact .inr ⟨div_pos (sub_pos.mpr hs) hm, hm,by rw [div_mul_cancel₀ _ hm.ne'];ring⟩

variable (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices)
include ce cv

theorem least {i : E ⊕ V} {t : ℚ}
    (pick : (select c β a edges vertices).1 = some (i,t)) :
    Trigger d t i ∧ Admissible d t ∧ (0 < t → ∀ e, ¬Tight s e) := by
  obtain ⟨hit,hmin,_⟩ := first_min (candidate c β a) (order edges vertices) pick
  have emem (e : E) : Sum.inl e ∈ order edges vertices := by simp [order,ce]
  have vmem (v : V) : Sum.inr v ∈ order edges vertices := by simp [order,cv]
  refine ⟨h.trigger i t hit,⟨fun v => ?_,fun e => ?_⟩,fun ht e he =>
    (not_le_of_gt ht) (hmin _ (emem e) _ (h.edge_tight e he))⟩
  · rcases (d.q.spent_nonneg v).eq_or_lt with hz|hp
    · simpa only [← hz,mul_zero,add_zero] using s.budget v
    have hle := (le_div_iff₀ hp).mp (hmin _ (vmem v) _ (h.vertex_moving v hp))
    linarith
  · rcases (d.q.load_nonneg g e).eq_or_lt with hz|hp
    · simpa only [← hz,mul_zero,add_zero] using s.load e
    have hle := (le_div_iff₀ hp).mp (hmin _ (emem e) _ (h.edge_moving e hp))
    linarith

theorem stop (none : (select c β a edges vertices).1 = Option.none) :
    (∀ e, ¬ Tight s e) ∧ ¬ d.moving := by
  have hnone := (none_iff (candidate c β a) (order edges vertices)).mp none
  have hn (i) : candidate c β a i = Option.none :=
    hnone i (by cases i <;> simp [order,ce,cv])
  constructor
  · intro e he
    have hh := (hn _).symm.trans (h.edge_tight e he)
    simp at hh
  · rintro (⟨v,hv⟩|⟨e,he⟩)
    · have hh := (hn _).symm.trans (h.vertex_moving v hv)
      simp at hh
    have hh := (hn _).symm.trans (h.edge_moving e he)
    simp at hh


/-- The selected row suffices to realize a decreasing growth step.
The only choices left here concern witnesses of the merger history. -/
theorem progress {i : E ⊕ V} {t : ℚ} (pick : (select c β a edges vertices).1 = some (i,t))
    {j : ℕ} (trail : Trail j s) :
    ∃ z : Run g Q flag c β, z.potential < s.potential ∧ Trail (j+1) z ∧
      ∃ ht : 0 ≤ t, z.p = s.p.add d.q t ht := by
  obtain ⟨trigger,ok,_⟩ := h.least ce cv pick
  rcases trigger with ⟨rfl,e,_,he⟩|⟨ht,hit⟩
  · obtain ⟨z,hz,hp⟩ := s.merge_step he.1 he.2
    refine ⟨z,hz,.merge trail hz hp ⟨e,he⟩,le_rfl,?_⟩
    rw [hp]
    cases s.p
    simp [Profile.add]
  let u := d.advance t ht.le ok.1 ok.2
  have sub : u.remaining ⊆ s.remaining := by
    intro v hv
    have hl : (s.p.add d.q t ht.le).spent v < β v := (mem_filter.mp hv).2
    rw [Profile.spent_add] at hl
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg ht.le (d.q.spent_nonneg v))) hl⟩
  cases i with
  | inl e =>
    obtain ⟨he,hbind⟩ := hit
    have tight : c e = u.p.load g e :=
      hbind.symm.trans (Profile.load_add _ _ _ _ ht.le e).symm
    obtain ⟨z,hz,hp⟩ := u.merge_step (d.cross he) tight
    have dec : z.potential < s.potential :=
      hz.trans_le (Nat.add_le_add_left (card_le_card sub) s.f.P.card)
    exact ⟨z,dec,.advance trail dec d t ht.le hp (.inr ⟨e,he,hbind⟩),ht.le,hp⟩
  | inr v =>
    obtain ⟨hv,hbind⟩ := hit
    have hold : v ∈ s.remaining := mem_filter.mpr ⟨mem_univ _,
      lt_of_le_of_ne (s.budget v) fun hs => hv.ne' (sum_eq_zero fun C _ => d.save v hs C)⟩
    have hnew : v ∉ u.remaining := by
      intro hx
      have hh : (s.p.add d.q t ht.le).spent v < β v := (mem_filter.mp hx).2
      rw [Profile.spent_add,hbind] at hh
      exact lt_irrefl _ hh
    have dec : u.potential < s.potential :=
      Nat.add_lt_add_left (card_lt_card ⟨sub,fun hn => hnew (hn hold)⟩) s.f.P.card
    exact ⟨u,dec,.advance trail dec d t ht.le rfl (.inl ⟨v,hv,hbind⟩),ht.le,rfl⟩

end Current

/-- A sequence of table queries. The last query is counted too. Each step
has a decreasing potential, applies the selected elapsed-time update, and
maintains the event accounting certificate. -/
inductive Execution (edges : List E) (vertices : List V) :
    ℕ → Run g Q flag c β → ℕ → ℕ → Finished g Q flag c β → Prop
  | stop {j : ℕ} {u : Run g Q flag c β} {f : Finished g Q flag c β}
      (trail : Trail j u) (d : Rates u) (a : Table V E) (cur : Current d a)
      (done : (select c β a edges vertices).1 = none)
      (endAt : f.elapsed = u.p.elapsed ∧ f.grow = u.p.grow ∧ f.pay = u.p.pay ∧ f.f = u.f) :
      Execution edges vertices j u 0 (select c β a edges vertices).2 f
  | step {j k n : ℕ} {u z : Run g Q flag c β} {f : Finished g Q flag c β}
      {i : E ⊕ V} {t : ℚ} (trail : Trail j u) (d : Rates u) (a : Table V E)
      (cur : Current d a) (pick : (select c β a edges vertices).1 = some (i,t))
      (dec : z.potential < u.potential) (update : ∃ ht : 0 ≤ t, z.p = u.p.add d.q t ht)
      (next : Execution edges vertices (j+1) z k n f) :
      Execution edges vertices j u (k+1) ((select c β a edges vertices).2 + n) f

theorem Execution.count {j k n : ℕ} {f : Finished g Q flag c β}
    (p : Execution edges vertices j s k n f) :
    k ≤ s.potential ∧ n = (k+1) * (edges.length + vertices.length) := by
  induction p with
  | stop => simp [work]
  | step _ _ _ _ _ _ _ _ ih =>
    rw [work,ih.2]
    exact ⟨by omega,by ring⟩

theorem execute (edges : List E) (vertices : List V) (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (s : Run g Q flag c β) (j : ℕ) (trail : Trail j s) :
    ∃ k n f, Execution edges vertices j s k n f := by
  obtain ⟨d⟩ := rates s
  obtain ⟨a,cur⟩ := has_table d
  cases h : (select c β a edges vertices).1 with
  | none =>
    obtain ⟨f,hf⟩ := d.stationary (cur.stop ce cv h).2 conn base
    exact ⟨_,_,f,.stop trail d a cur h hf⟩
  | some pair =>
    obtain ⟨i,t⟩ := pair
    obtain ⟨z,hz,pt,update⟩ := cur.progress ce cv h trail
    obtain ⟨k,n,f,p⟩ := execute edges vertices ce cv conn base z (j+1) pt
    exact ⟨_,_,f,.step trail d a cur h hz update p⟩
termination_by s.potential
decreasing_by exact hz

/-- Total number of resource-table inspections through a complete growth,
for arbitrary input orders without repetitions. -/
theorem full (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ)
    (edges : List E) (vertices : List V) (ne : edges.Nodup) (nv : vertices.Nodup)
    (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (hc : ∀ e, 0 ≤ c e) (hb : ∀ v, 0 ≤ β v) :
    ∃ (s : Run g Q flag c β) (k n : ℕ) (f : Finished g Q flag c β),
      s.p = Profile.empty Q flag ∧ Execution edges vertices 0 s k n f ∧
      k ≤ 2 * Fintype.card V ∧ n ≤ (2 * Fintype.card V + 1) * (Fintype.card E + Fintype.card V) := by
  obtain ⟨a,ha⟩ := Forest.initial g Q base
  let s : Run g Q flag c β := ⟨a, Profile.empty Q flag, fun _ _ => rfl,
    by simpa [Profile.empty, Profile.spent] using hb,
    by simpa [Profile.empty, Profile.load] using hc, by simp [ha],
    fun _ hl => (lt_irrefl _ hl).elim⟩
  obtain ⟨k,n,f,p⟩ := execute edges vertices ce cv conn base s 0 (.start s rfl)
  have hk := p.count.1.trans s.count
  refine ⟨s,k,n,f,rfl,p,hk,?_⟩
  have he : edges.toFinset = univ := by ext e; simp [ce]
  have hv : vertices.toFinset = univ := by ext v; simp [cv]
  rw [p.count.2, ← List.toFinset_card_of_nodup ne, ← List.toFinset_card_of_nodup nv,
    he,hv,card_univ,card_univ]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _)

end PCTSP.Growth.Next
