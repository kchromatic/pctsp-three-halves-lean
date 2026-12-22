module

public import PCTSP.Ordered

@[expose] public section

/-!
# The two-terminal and multiple-depot specializations

A connected component meets a depot exactly when no shore containing
a visited point and avoiding every depot has zero traversal count.
Both equivalences below preserve the visit set and all multiplicities.
-/

namespace PCTSP.Routing
open Finset Model

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {g : Graph V E} {s t a b : V} {U W D : Finset V} {m n : E → ℕ} {e : E}

/-- One connected component; the prescribed boundary is the symmetric
difference of the two endpoint singletons. -/
structure Stroll (g : Graph V E) (s t : V) (W : Finset V) (n : E → ℕ) : Prop where
  start : s ∈ W
  finish : t ∈ W
  supp : ∀ i, 0 < n i → g.a i ∈ W ∧ g.b i ∈ W
  conn : ∀ S : Finset V, s ∉ S → ∀ v ∈ S, v ∈ W → 0 < ∑ i ∈ g.cut S, n i
  boundary : ∀ S, Odd (∑ i ∈ g.cut S, n i) ↔
    (s ∈ S ∧ t ∉ S) ∨ (t ∈ S ∧ s ∉ S)

omit [Fintype V] [Fintype E] in
lemma cut_at (w : Walk g a b W m) (he : 0 < m e) :
    ∃ u v U D i j, Adj g e u v ∧ Walk g a u U i ∧ Walk g v b D j ∧
      W = U ∪ D ∧ m = unitEdge e + (i+j) := by
  induction w with
  | stay => simp at he
  | @step p q r f W n h tail ih =>
    by_cases hfe : f = e
    · subst f
      exact ⟨p,q,_,_,_,_,h,Walk.stay _,tail,by ext; simp,by simp⟩
    · obtain ⟨u,v,A,B,i,j,h₁,w₁,w₂,rfl,rfl⟩ := ih (by simpa [unitEdge,Ne.symm hfe] using he)
      refine ⟨u,v,_,_,_,_,h₁,Walk.step h w₁,w₂,?_,?_⟩
      · ext; simp [or_assoc]
      · ac_rfl

omit [Fintype V] in
theorem stroll_iff (edge : Adj g e s t) : Walk g s t W n ↔ Stroll g s t W n := by
  constructor
  · intro p
    exact ⟨p.start,p.finish,p.support,p.cross,p.parity⟩
  intro h
  have ht : Tour g s W (unitEdge e + n) := by
    refine ⟨h.start, ?_, ?_, ?_⟩
    · intro i hi
      by_cases he : i = e
      · subst i
        rcases edge with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [h₁,h₂,h.start,h.finish]
      · exact h.supp i (by simpa [unitEdge,he] using hi)
    · intro S hs v hv hw
      simp only [Pi.add_apply, sum_add_distrib]
      exact lt_of_lt_of_le (h.conn S hs v hv hw) (Nat.le_add_left _ _)
    · intro S
      simp only [Pi.add_apply, sum_add_distrib, unit_sum,Nat.even_iff]
      have hpar := h.boundary S
      rw [← adj_cross edge S, Nat.odd_iff] at hpar
      by_cases he : e ∈ g.cut S
      · have := hpar.mpr he
        rw [ite_eq_left he]; omega
      · have := mt hpar.mp he
        rw [ite_eq_right he]; omega
  obtain ⟨u,v,A,B,i,j,had,wu,wv,hW,hm⟩ := cut_at ht.euler (e := e) (by simp [unitEdge])
  have hn := add_left_cancel hm
  have p := wv.append wu
  rw [union_comm,add_comm,← hW,← hn] at p
  have huv : (v = s ∧ u = t) ∨ (v = t ∧ u = s) := by
    rcases edge with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases had with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
      simp_all only [true_and,or_true,true_or,eq_self]
  rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p
  · exact Ordered.reverse_walk p

theorem metric_stroll {k : V × V → ℕ} :
    Walk (pairs V) s t W k ↔ Stroll (pairs V) s t W k :=
  stroll_iff (e := (s,t)) (Or.inl ⟨rfl,rfl⟩)

/-- The singleton-part, empty-boundary instance on depots D. -/
structure DepotGraph (g : Graph V E) (D W : Finset V) (n : E → ℕ) : Prop where
  depots : D ⊆ W
  supp : ∀ e, 0 < n e → g.a e ∈ W ∧ g.b e ∈ W
  conn : ∀ S : Finset V, Disjoint S D → ∀ v ∈ S, v ∈ W → 0 < ∑ e ∈ g.cut S, n e
  even : ∀ S, Even (∑ e ∈ g.cut S, n e)

/-- One closed walk per listed depot. A walk may stay at its depot. -/
inductive Fleet (g : Graph V E) : List V → Finset V → (E → ℕ) → Prop
  | nil : Fleet g [] ∅ 0
  | cons {r rs A B i j} (tour : Walk g r r A i) (rest : Fleet g rs B j) :
      Fleet g (r::rs) (A∪B) (i+j)

variable {rs : List V}

omit [Fintype V] in
theorem Fleet.combine (f : Fleet g rs W n) : DepotGraph g rs.toFinset W n := by
  induction f with
  | nil =>
    refine ⟨by simp, by simp, by simp, fun S => ?_⟩
    simp
  | @cons r rs A B i j p _ ih =>
    rw [List.toFinset_cons]
    refine ⟨insert_subset (mem_union_left _ p.start) (ih.depots.trans subset_union_right),
      ?_,?_,?_⟩
    · intro e he
      simp only [Pi.add_apply] at he
      rcases Nat.add_pos_iff_pos_or_pos.mp he with hi|hj
      · exact ⟨mem_union_left _ (p.support _ hi).1,mem_union_left _ (p.support _ hi).2⟩
      · exact ⟨mem_union_right _ (ih.supp _ hj).1,mem_union_right _ (ih.supp _ hj).2⟩
    · intro S hd v hv hw
      simp only [Pi.add_apply,sum_add_distrib]
      rcases mem_union.mp hw with ha|hb
      · have hr : r ∉ S := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
        exact lt_of_lt_of_le (p.cross S hr v hv ha) (Nat.le_add_right _ _)
      · exact lt_of_lt_of_le (ih.conn S (hd.mono_right (subset_insert _ _)) v hv hb)
          (Nat.le_add_left _ _)
    · intro S
      simp only [Pi.add_apply,sum_add_distrib]
      exact (p.tour.even S).add (ih.even S)


/-- Membership in a closed shore is unchanged along used edges. -/
def Closed (g : Graph V E) (n : E → ℕ) (C : Finset V) : Prop :=
  ∀ i, 0 < n i → (g.a i ∈ C ↔ g.b i ∈ C)

def part (g : Graph V E) (n : E → ℕ) (C : Finset V) (i : E) : ℕ :=
  if g.a i ∈ C then n i else 0

noncomputable def component (g : Graph V E) (n : E → ℕ) (r : V) : Finset V := by
  classical
  exact univ.filter fun v => ∀ A, Closed g n A → r ∈ A → v ∈ A

variable {C : Finset V} {r : V}

omit [DecidableEq E] [Fintype E] in
lemma Closed.compl (hc : Closed g n C) : Closed g n Cᶜ := by
  intro i hi
  simp [hc i hi]

omit [DecidableEq E] [Fintype E] in
lemma mem_component {v : V} :
    v ∈ component g n r ↔ ∀ A, Closed g n A → r ∈ A → v ∈ A := by
  classical
  simp [component]

omit [DecidableEq E] [Fintype E] in
lemma root_mem : r ∈ component g n r := mem_component.mpr fun _ _ h => h

omit [DecidableEq E] [Fintype E] in
lemma component_closed (g : Graph V E) (n : E → ℕ) (r : V) :
    Closed g n (component g n r) := by
  intro i hi
  rw [mem_component,mem_component]
  constructor
  · intro h A hA hr; exact (hA i hi).mp (h A hA hr)
  · intro h A hA hr; exact (hA i hi).mpr (h A hA hr)

omit [DecidableEq E] [Fintype V] in
lemma part_cut (hc : Closed g n C) (S : Finset V) :
    ∑ i ∈ g.cut S, part g n C i = ∑ i ∈ g.cut (S ∩ C), n i := by
  rw [Graph.cut, Graph.cut, sum_filter, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hn : n i = 0
  · simp [part,hn]
  · have hh := hc i (Nat.pos_of_ne_zero hn)
    by_cases h : g.b i ∈ C <;> simp [part,hh,h]

omit [DecidableEq E] [Fintype V] in
lemma zero_closed (hz : ∑ i ∈ g.cut C, n i = 0) : Closed g n C := by
  intro i hi
  have hn : i ∉ g.cut C := fun h =>
    (not_lt_of_ge (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) h)) (hz ▸ hi)
  constructor
  · intro h; by_contra hb; exact hn (mem_filter.mpr ⟨mem_univ _,.inl ⟨h,hb⟩⟩)
  · intro h; by_contra ha; exact hn (mem_filter.mpr ⟨mem_univ _,.inr ⟨h,ha⟩⟩)

omit [DecidableEq E] in
lemma DepotGraph.root_tour (h : DepotGraph g D W n) (r : V) :
    Tour g r (component g n r) (part g n (component g n r)) := by
  have hc := component_closed g n r
  refine ⟨root_mem, ?_, ?_, ?_⟩
  · intro i hi
    rw [part] at hi
    split at hi
    · rename_i hI; exact ⟨hI,(hc i hi).mp hI⟩
    · exact (lt_irrefl _ hi).elim
  · intro S hs v hv hw
    rw [part_cut hc]
    by_contra hn
    have hcl := (zero_closed (Nat.eq_zero_of_not_pos hn)).compl
    have hmem := mem_component.mp hw _ hcl (by simp [hs])
    exact mem_compl.mp hmem (mem_inter.mpr ⟨hv,hw⟩)
  · intro S
    rw [part_cut hc]
    exact h.even _

omit [DecidableEq E] in
lemma DepotGraph.remove (h : DepotGraph g (insert r D) W n) :
    DepotGraph g D ((W \ component g n r) ∪ D) (part g n (component g n r)ᶜ) := by
  let C := component g n r
  have hc : Closed g n Cᶜ := (component_closed _ _ _).compl
  refine ⟨subset_union_right, ?_, ?_, ?_⟩
  · intro i hi
    rw [part] at hi
    split at hi
    · rename_i hI
      exact ⟨mem_union_left _ (mem_sdiff.mpr ⟨(h.supp i hi).1,mem_compl.mp hI⟩),
        mem_union_left _ (mem_sdiff.mpr ⟨(h.supp i hi).2,mem_compl.mp ((hc i hi).mp hI)⟩)⟩
    · exact (lt_irrefl _ hi).elim
  · intro S hd v hv hw
    have hw' := mem_sdiff.mp ((mem_union.mp hw).resolve_right (disjoint_left.mp hd hv))
    rw [part_cut hc]
    apply h.conn _ _ v (mem_inter.mpr ⟨hv,mem_compl.mpr hw'.2⟩) hw'.1
    apply disjoint_left.mpr
    intro x hx h'
    rcases mem_insert.mp h' with rfl | h'
    · exact mem_compl.mp (mem_inter.mp hx).2 root_mem
    · exact disjoint_left.mp hd (mem_inter.mp hx).1 h'
  · intro S
    rw [part_cut hc]
    exact h.even _

/-- Assign the component of the first depot to it; depots of the same
component left in the tail will be served by stationary walks. -/
theorem decompose (h : DepotGraph g rs.toFinset W n) : Fleet g rs W n := by
  induction rs generalizing W n with
  | nil =>
    have hW : W = ∅ := by
      ext v
      simp only [notMem_empty,iff_false]
      intro hv
      have hpos := h.conn univ (by simp) v (mem_univ _) hv
      have he : g.cut univ = ∅ := by ext; simp [Graph.cut]
      simp [he] at hpos
    have hn : n = 0 := by
      funext i
      change n i = 0
      by_contra hi
      have hm := (h.supp i (Nat.pos_of_ne_zero hi)).1
      simp [hW] at hm
    subst W n
    exact Fleet.nil
  | cons r rs ih =>
    rw [List.toFinset_cons] at h
    let C := component g n r
    have hp := (h.root_tour r).euler
    have hrest := ih h.remove
    have hc : C ⊆ W := by
      intro v hv
      apply mem_component.mp hv W _ (h.depots (mem_insert_self _ _))
      intro i hi
      exact iff_of_true (h.supp i hi).1 (h.supp i hi).2
    have hd : rs.toFinset ⊆ W := (subset_insert _ _).trans h.depots
    have he : C ∪ ((W \ C) ∪ rs.toFinset) = W := by
      rw [← union_assoc, union_sdiff_of_subset hc,union_eq_left.mpr hd]
    have hn : part g n C + part g n Cᶜ = n := by
      funext i
      by_cases hi : g.a i ∈ C <;> simp [part,hi]
    have hfull := Fleet.cons hp hrest
    rw [he,hn] at hfull
    exact hfull

theorem fleet_iff : Fleet g rs W n ↔ DepotGraph g rs.toFinset W n :=
  ⟨Fleet.combine,decompose⟩

end PCTSP.Routing
