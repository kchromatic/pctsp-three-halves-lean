module

public import PCTSP.Assembly
public import PCTSP.Walk
public import PCTSP.Joins

@[expose] public section

/-! Explicit edge-by-edge Euler decoding for a connected even
multigraph, using greedy closed trails and splicing. The cost of this
algorithm is output-sensitive in the total edge multiplicity. -/
namespace PCTSP.ExecutableEulerV8
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E]

abbrev Route (V E : Type) := List (E × V)

/-- A route lists each traversed edge together with its arrival vertex;
its initial vertex is kept separately. -/
def finish : V → Route V E → V
  | v, [] => v
  | _, (_,w)::p => finish w p

def visits : V → Route V E → Finset V
  | v, [] => {v}
  | v, (_,w)::p => insert v (visits w p)

def counts : Route V E → E → ℕ
  | [] => 0
  | (e,_)::p => unitEdge e + counts p

def Valid (g : Graph V E) : V → Route V E → Prop
  | _, [] => True
  | v, (e,w)::p => Adj g e v w ∧ Valid g w p

theorem toWalk {g : Graph V E} (v : V) (p : Route V E)
    (h : Valid g v p) : Walk g v (finish v p) (visits v p) (counts p) := by
  induction p generalizing v with
  | nil => exact Walk.stay _
  | cons a p ih =>
    obtain ⟨e,w⟩ := a
    exact Walk.step h.1 (ih w h.2)

omit [DecidableEq E] in
theorem start_mem (v : V) (p : Route V E) : v ∈ visits v p := by
  cases p with
  | nil => simp [visits]
  | cons a p => obtain ⟨e,w⟩ := a; simp [visits]

omit [DecidableEq V] [DecidableEq E] in
theorem finish_append (v : V) (p q : Route V E) :
    finish v (p ++ q) = finish (finish v p) q := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih => obtain ⟨e,w⟩ := a; exact ih w

omit [DecidableEq E] in
theorem visits_append (v : V) (p q : Route V E) :
    visits v (p ++ q) = visits v p ∪ visits (finish v p) q := by
  induction p generalizing v with
  | nil => simpa [visits,finish] using
      (union_eq_right.mpr (singleton_subset_iff.mpr (start_mem v q))).symm
  | cons a p ih =>
    obtain ⟨e,w⟩ := a
    simp [visits, finish, ih w, insert_union]

omit [DecidableEq V] in
theorem counts_append (p q : Route V E) : counts (p ++ q) = counts p + counts q := by
  induction p with
  | nil => simp [counts]
  | cons a p ih =>
    obtain ⟨e,w⟩ := a
    simp [counts,ih,add_assoc]

omit [DecidableEq V] [DecidableEq E] in
theorem valid_append {g : Graph V E} (v : V) (p q : Route V E)
    (hp : Valid g v p) (hq : Valid g (finish v p) q) : Valid g v (p ++ q) := by
  induction p generalizing v with
  | nil => exact hq
  | cons a p ih =>
    obtain ⟨e,w⟩ := a
    exact ⟨hp.1,ih w hp.2 hq⟩

/-- Decrement a single edge multiplicity, if positive. -/
def dec (n : E → ℕ) (e : E) : E → ℕ := fun i => n i - unitEdge e i

theorem dec_add (n : E → ℕ) (e : E) (he : 0 < n e) :
    unitEdge e + dec n e = n := by
  funext i
  by_cases hi : i = e
  · subst i; simp [dec,unitEdge]; omega
  · simp [dec,unitEdge,hi]

/-- Search the prescribed edge order for an available edge incident
to the given vertex. This includes loops (arrival = departure). -/
def next (g : Graph V E) (n : E → ℕ) (v : V) : List E → Option (E × V)
  | [] => none
  | e::es =>
    if 0 < n e then
      if g.a e = v then some (e,g.b e)
      else if g.b e = v then some (e,g.a e)
      else next g n v es
    else next g n v es

omit [DecidableEq E] in
theorem next_some {g : Graph V E} {n : E → ℕ} {v w : V} {e : E}
    {es : List E} (h : next g n v es = some (e,w)) :
    0 < n e ∧ Adj g e v w := by
  induction es with
  | nil => simp [next] at h
  | cons i es ih =>
    simp only [next] at h
    split at h
    next hi =>
      split at h
      next ha =>
        obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
        exact ⟨hi,.inl ⟨ha,rfl⟩⟩
      next hna =>
        split at h
        next hb =>
          obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
          exact ⟨hi,.inr ⟨rfl,hb⟩⟩
        next => exact ih h
    next => exact ih h

omit [DecidableEq E] in
theorem next_none {g : Graph V E} {n : E → ℕ} {v : V}
    {es : List E} (h : next g n v es = none) :
    ∀ e ∈ es, g.a e = v ∨ g.b e = v → n e = 0 := by
  induction es with
  | nil => simp
  | cons i es ih =>
    intro e he hinc
    simp only [next] at h
    split at h
    next hi =>
      split at h
      next => simp at h
      next ha =>
        split at h
        next => simp at h
        next hb =>
          rcases List.mem_cons.mp he with rfl|he
          · exact (hinc.elim ha hb).elim
          · exact ih h e he hinc
    next hi =>
      rcases List.mem_cons.mp he with rfl|he
      · omega
      · exact ih h e he hinc

variable [Fintype E]
def total (n : E → ℕ) : ℕ := ∑ e, n e

omit [DecidableEq E] in
theorem total_add (n m : E → ℕ) : total (n + m) = total n + total m := by
  simp [total,Finset.sum_add_distrib]

theorem total_unit (e : E) : total (unitEdge e) = 1 := by
  simp [total,unit_sum]

theorem total_dec (n : E → ℕ) (e : E) (he : 0 < n e) :
    1 + total (dec n e) = total n := by
  rw [← total_unit e,← total_add, dec_add n e he]

omit [DecidableEq V] in
theorem total_counts (p : Route V E) : total (counts p) = p.length := by
  induction p with
  | nil => simp [total,counts]
  | cons a p ih => obtain ⟨e,w⟩ := a; simp [counts,total_add,total_unit,ih,Nat.add_comm]

/-- Build one trail, stopping whenever no residual edge is incident.
The fuel can be set to total n. -/
def trail (g : Graph V E) (es : List E) : ℕ → V → (E → ℕ) → Route V E
  | 0, _, _ => []
  | k+1, v, n => match next g n v es with
    | none => []
    | some (e,w) => (e,w)::trail g es k w (dec n e)

theorem trail_spec {g : Graph V E} {es : List E} (hall : ∀ e : E, e ∈ es)
    (k : ℕ) (v : V) (n : E → ℕ) (hf : total n ≤ k) :
    let p := trail g es k v n
    Valid g v p ∧ counts p ≤ n ∧
      ∀ e, (g.a e = finish v p ∨ g.b e = finish v p) → counts p e = n e := by
  induction k generalizing v n with
  | zero =>
    have hz : ∀ e, n e = 0 := by
      intro e
      have hh : n e ≤ total n := single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ e)
      omega
    simp [trail,Valid,counts,finish,hz]
  | succ k ih =>
    cases h : next g n v es with
    | none =>
      simp only [trail,h,Valid,counts,finish]
      exact ⟨trivial,fun e => Nat.zero_le _,fun e he => (next_none h e (hall e) he).symm⟩
    | some a =>
      obtain ⟨e,w⟩ := a
      obtain ⟨he,ha⟩ := next_some h
      have hh := total_dec n e he
      have hk : total (dec n e) ≤ k := by omega
      obtain ⟨hp,hb,hc⟩ := ih w (dec n e) hk
      simp only [trail,h,Valid,finish,counts]
      refine ⟨⟨ha,hp⟩,?_,?_⟩
      · intro i
        have h' := hb i
        have hd := congrFun (dec_add n e he) i
        change unitEdge e i + dec n e i = n i at hd
        change unitEdge e i + counts (trail g es k w (dec n e)) i ≤ n i
        exact (Nat.add_le_add_left h' _).trans_eq hd
      · intro i hi
        have h' := hc i hi
        have hd := congrFun (dec_add n e he) i
        change unitEdge e i + dec n e i = n i at hd
        change unitEdge e i + counts (trail g es k w (dec n e)) i = n i
        omega

/-- The maximal trail closes under the even-cut hypothesis. -/
theorem trail_closed {g : Graph V E} {es : List E} (hall : ∀ e : E, e ∈ es)
    (k : ℕ) (v : V) (n : E → ℕ) (hf : total n ≤ k)
    (heven : ∀ S : Finset V, Even (∑ e ∈ g.cut S, n e)) :
    finish v (trail g es k v n) = v := by
  obtain ⟨hp,_,hfull⟩ := trail_spec (g := g) hall k v n hf
  let p := trail g es k v n
  let w := finish v p
  have hw := toWalk v p hp
  by_contra hn
  change w ≠ v at hn
  have ho : Odd (∑ e ∈ g.cut {w}, counts p e) :=
    (hw.parity {w}).mpr (.inr ⟨mem_singleton_self _,by simpa [eq_comm] using hn⟩)
  have heq : ∑ e ∈ g.cut {w}, counts p e = ∑ e ∈ g.cut {w}, n e := by
    refine sum_congr rfl fun e he => ?_
    have h := (mem_filter.mp he).2
    exact hfull e (h.imp (fun a => mem_singleton.mp a.1) (fun a => mem_singleton.mp a.1))
  rw [heq] at ho
  exact Nat.not_odd_iff_even.mpr (heven _) ho


/-- Insert a closed trail at the first occurrence of v on the old route.
No search over permutations or alternative Euler tours is involved. -/
def splice (v : V) (q : Route V E) : V → Route V E → Route V E
  | r, [] => if r = v then q else []
  | r, (e,w)::p => if r = v then q ++ ((e,w)::p) else (e,w)::splice v q w p

omit [Fintype E] in
theorem splice_spec {g : Graph V E} (v : V) (q : Route V E)
    (hq : Valid g v q) (hclose : finish v q = v)
    (r : V) (p : Route V E) (hv : v ∈ visits r p) (hp : Valid g r p) :
    let s := splice v q r p
    Valid g r s ∧ finish r s = finish r p ∧ counts s = counts p + counts q := by
  induction p generalizing r with
  | nil =>
    have he : v = r := mem_singleton.mp hv
    subst r
    simp [splice,finish,counts,hq,hclose]
  | cons a p ih =>
    obtain ⟨e,w⟩ := a
    by_cases hr : r = v
    · subst r
      simp only [splice,if_pos rfl,if_true,finish_append,counts_append,hclose]
      exact ⟨valid_append v q ((e,w)::p) hq (hclose.symm ▸ hp),trivial,add_comm _ _⟩
    · have htail : v ∈ visits w p :=
        (mem_insert.mp hv).resolve_left (Ne.symm hr)
      obtain ⟨hvalid,hfin,hcnt⟩ := ih w htail hp.2
      simp only [splice,if_neg hr,Valid,finish,counts]
      exact ⟨⟨hp.1,hvalid⟩,hfin,by rw [hcnt,add_assoc]⟩

/-- Choose the first vertex visited by the current route at which an
unused edge copy is available. -/
def pickVertex (g : Graph V E) (es : List E) (n : E → ℕ) :
    V → Route V E → Option V
  | r, [] => if (next g n r es).isSome then some r else none
  | r, (_,w)::p => if (next g n r es).isSome then some r else pickVertex g es n w p

omit [DecidableEq E] [Fintype E] in
theorem pick_some {g : Graph V E} {es : List E} {n : E → ℕ}
    (r : V) (p : Route V E) {v : V} (h : pickVertex g es n r p = some v) :
    v ∈ visits r p ∧ (next g n v es).isSome := by
  induction p generalizing r with
  | nil =>
    simp only [pickVertex] at h
    split at h
    next ht =>
      obtain rfl := Option.some.inj h
      exact ⟨start_mem _ _,ht⟩
    next => contradiction
  | cons a p ih =>
    obtain ⟨e,w⟩ := a
    simp only [pickVertex] at h
    split at h
    next ht =>
      obtain rfl := Option.some.inj h
      exact ⟨start_mem _ _,ht⟩
    next =>
      obtain ⟨hv,hn⟩ := ih w h
      exact ⟨mem_insert_of_mem hv,hn⟩

omit [DecidableEq E] [Fintype E] in
theorem pick_none {g : Graph V E} {es : List E} {n : E → ℕ}
    (r : V) (p : Route V E) (h : pickVertex g es n r p = none) :
    ∀ v ∈ visits r p, next g n v es = none := by
  induction p generalizing r with
  | nil =>
    simp only [pickVertex] at h
    split at h
    next => contradiction
    next ht =>
      intro v hv
      have he : v = r := mem_singleton.mp hv
      subst v
      cases h' : next g n r es
      · rfl
      · simp [h'] at ht
  | cons a p ih =>
    obtain ⟨e,w⟩ := a
    simp only [pickVertex] at h
    split at h
    next => contradiction
    next ht =>
      intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · cases h' : next g n v es
        · rfl
        · simp [h'] at ht
      · exact ih w h v hv

/-- Residual multiplicities after a given route. -/
def residual (n : E → ℕ) (p : Route V E) : E → ℕ := fun e => n e - counts p e

omit [DecidableEq V] [Fintype E] in
theorem residual_add (n : E → ℕ) (p : Route V E) (hp : counts p ≤ n) :
    counts p + residual n p = n := by
  funext e
  have he := hp e
  change counts p e ≤ n e at he
  change counts p e + (n e - counts p e) = n e
  omega

omit [DecidableEq V] in
theorem total_residual_add (n : E → ℕ) (p : Route V E) (hp : counts p ≤ n) :
    p.length + total (residual n p) = total n := by
  rw [← total_counts p,← total_add,residual_add n p hp]

theorem residual_even {g : Graph V E} {r : V} {n : E → ℕ}
    (p : Route V E) (hp : Valid g r p) (hclose : finish r p = r) (hcount : counts p ≤ n)
    (he : ∀ S : Finset V, Even (∑ e ∈ g.cut S, n e)) :
    ∀ S : Finset V, Even (∑ e ∈ g.cut S, residual n p e) := by
  intro S
  have hw := toWalk r p hp
  rw [hclose] at hw
  have he' := hw.tour.even S
  have hs : (∑ e ∈ g.cut S, counts p e) + (∑ e ∈ g.cut S, residual n p e) =
      ∑ e ∈ g.cut S, n e := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    exact congrFun (residual_add n p hcount) e
  have hn := he S
  rw [Nat.even_iff] at he' hn ⊢
  omega

omit [Fintype E] in
/-- A nonempty residual adjacency makes the greedy trail use at least
one edge, provided it has positive fuel. -/
theorem trail_nonempty {g : Graph V E} {es : List E} {n : E → ℕ} {v : V}
    (k : ℕ) (h : (next g n v es).isSome) :
    0 < (trail g es (k+1) v n).length := by
  cases h' : next g n v es with
  | none => simp [h'] at h
  | some a => obtain ⟨e,w⟩ := a; simp [trail,h']

variable [Fintype V]

/-- If every vertex of a closed route is saturated, connectivity of the
original tour implies that the route used all multiplicities. -/
theorem saturated {g : Graph V E} {r : V} {n : E → ℕ} {W : Finset V}
    (d : Tour g r W n) (p : Route V E) (hp : Valid g r p)
    (hcount : counts p ≤ n)
    (hfull : ∀ v ∈ visits r p, ∀ e, g.a e = v ∨ g.b e = v → counts p e = n e) :
    counts p = n ∧ visits r p = W := by
  let D := visits r p
  let a := counts p
  have hw := toWalk r p hp
  have hsub : D ⊆ W := hw.visited d.root (fun e h => d.supp e (h.trans_le (hcount e)))
  have hz : ∀ e ∈ g.cut D, n e = 0 := by
    intro e he
    have hc := (mem_filter.mp he).2
    have hne : a e = n e := by
      rcases hc with h|h
      · exact hfull _ h.1 e (.inl rfl)
      · exact hfull _ h.1 e (.inr rfl)
    by_contra hn
    have hap : 0 < counts p e := by change 0 < a e; rw [hne]; exact Nat.pos_of_ne_zero hn
    obtain ⟨ha,hb⟩ := hw.support e hap
    exact hc.elim (fun h => h.2 hb) (fun h => h.2 ha)
  have heq : D = W := by
    apply Subset.antisymm hsub
    intro v hv
    by_contra hnot
    have hrD : r ∈ D := start_mem r p
    have hrDc : r ∉ Dᶜ := by simpa using hrD
    have hvDc : v ∈ Dᶜ := mem_compl.mpr hnot
    have hconn := d.conn Dᶜ hrDc v hvDc hv
    rw [compl_cut,sum_eq_zero hz] at hconn
    omega
  have hcnt : counts p = n := by
    funext e
    by_cases he : n e = 0
    · exact le_antisymm (hcount e) (he ▸ Nat.zero_le _)
    · have hmem : g.a e ∈ D := by rw [heq]; exact (d.supp e (Nat.pos_of_ne_zero he)).1
      exact hfull _ hmem e (.inl rfl)
  exact ⟨hcnt,heq⟩

/-- The second branch computes a closed greedy trail and splices it at a
visited vertex with unused incidence. The fuel bounds the number of such
splices. Each successful splice consumes at least one unused edge. -/
def complete (g : Graph V E) (es : List E) (r : V) (n : E → ℕ) :
    ℕ → Route V E → Route V E
  | 0, p => p
  | k+1, p =>
    let m := residual n p
    match pickVertex g es m r p with
    | none => p
    | some v =>
      let q := trail g es (total m) v m
      complete g es r n k (splice v q r p)

theorem complete_spec {g : Graph V E} {r : V} {W : Finset V} {n : E → ℕ}
    (d : Tour g r W n) {es : List E} (hall : ∀ e : E, e ∈ es)
    (k : ℕ) (p : Route V E) (hp : Valid g r p) (hclose : finish r p = r)
    (hcount : counts p ≤ n) (hf : total (residual n p) ≤ k) :
    let q := complete g es r n k p
    Valid g r q ∧ finish r q = r ∧ counts q = n ∧ visits r q = W := by
  induction k generalizing p with
  | zero =>
    have hz : ∀ e, residual n p e = 0 := by
      intro e
      have h := single_le_sum (f := residual n p) (fun _ _ => Nat.zero_le _) (mem_univ e)
      change residual n p e ≤ total (residual n p) at h
      omega
    obtain ⟨hc,hs⟩ := saturated d p hp hcount (by
      intro v hv e he
      have h := hz e
      have h' := congrFun (residual_add n p hcount) e
      change counts p e + residual n p e = n e at h'
      omega)
    exact ⟨hp,hclose,hc,hs⟩
  | succ k ih =>
    let m := residual n p
    cases h : pickVertex g es m r p with
    | none =>
      obtain ⟨hc,hs⟩ := saturated d p hp hcount (by
        intro v hv e he
        have hzero := next_none (pick_none r p h v hv) e (hall e) he
        have h' := congrFun (residual_add n p hcount) e
        change counts p e + m e = n e at h'
        omega)
      simpa only [complete,show pickVertex g es (residual n p) r p = none from h] using
        And.intro hp (And.intro hclose (And.intro hc hs))
    | some v =>
      let q := trail g es (total m) v m
      obtain ⟨hv,hnext⟩ := pick_some r p h
      obtain ⟨hq,hqc,_⟩ := trail_spec (g := g) hall (total m) v m le_rfl
      have hqclose : finish v q = v :=
        trail_closed (g := g) hall (total m) v m le_rfl (residual_even p hp hclose hcount d.even)
      let s := splice v q r p
      obtain ⟨hs,hsfin,hsc⟩ := splice_spec v q hq hqclose r p hv hp
      have hclose' : finish r s = r := hsfin.trans hclose
      have hscount : counts s ≤ n := by
        intro e
        change counts s e ≤ n e
        rw [show counts s = counts p + counts q from hsc]
        have h' := hqc e
        have h'' := congrFun (residual_add n p hcount) e
        change counts p e + m e = n e at h''
        exact (Nat.add_le_add_left h' _).trans_eq h''
      have hn : 0 < total m := by
        cases hh : next g m v es with
        | none => simp [hh] at hnext
        | some a =>
          obtain ⟨e,w⟩ := a
          exact (next_some hh).1.trans_le
            (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ e))
      have hpos : 0 < q.length := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        change 0 < (trail g es (total m) v m).length
        rw [hj]
        exact trail_nonempty j hnext
      have hsize : s.length = p.length + q.length := by
        rw [← total_counts s,show counts s = counts p + counts q from hsc,total_add,total_counts,total_counts]
      have hprog : total (residual n s) ≤ k := by
        have h0 := total_residual_add n p hcount
        have h1 := total_residual_add n s hscount
        omega
      have H := ih s hs hclose' hscount hprog
      simp only [complete,show pickVertex g es (residual n p) r p = some v from h]
      exact H

/-- The actual deterministic Euler decoder. It starts with the empty
route at the original root and performs at most total n splices. -/
def decode (g : Graph V E) (es : List E) (r : V) (n : E → ℕ) : Route V E :=
  complete g es r n (total n) []

theorem decode_spec {g : Graph V E} {r : V} {W : Finset V} {n : E → ℕ}
    (d : Tour g r W n) (es : List E) (hall : ∀ e : E, e ∈ es) :
    let p := decode g es r n
    Valid g r p ∧ finish r p = r ∧ counts p = n ∧ visits r p = W ∧ p.length = total n := by
  have hf : total (residual n ([] : Route V E)) ≤ total n := by
    have he : residual n ([] : Route V E) = n := by funext e; simp [residual,counts]
    exact he ▸ le_rfl
  obtain ⟨hvalid,hclose,hcount,hvisits⟩ := complete_spec d hall (total n) [] trivial rfl
    (fun e => Nat.zero_le _) hf
  exact ⟨hvalid,hclose,hcount,hvisits,by rw [← total_counts,show counts (decode g es r n) = n from hcount]⟩

/-- The actual list returned by decode implies the original Walk
predicate with the exact input multiset and the exact vertex set. -/
theorem decode_walk {g : Graph V E} {r : V} {W : Finset V} {n : E → ℕ}
    (d : Tour g r W n) (es : List E) (hall : ∀ e : E, e ∈ es) :
    let p := decode g es r n
    Walk g r (finish r p) (visits r p) (counts p) ∧ finish r p = r ∧ visits r p = W ∧ counts p = n := by
  obtain ⟨hvalid,hclose,hcount,hvisits,_⟩ := decode_spec d es hall
  exact ⟨toWalk r _ hvalid,hclose,hvisits,hcount⟩


/-! ## Output and explicit edge-inspection accounting

The following cost recurrence counts probes of individual edge labels
in the actual nested searches. Other primitive operations (forming the
residual, evaluating its components, appending and splicing lists) are
not identified with these probes. -/

/-- Exact number of edge labels inspected by next on its actual branch. -/
def nextProbes (g : Graph V E) (n : E → ℕ) (v : V) : List E → ℕ
  | [] => 0
  | e::es =>
    if 0 < n e then
      if g.a e = v then 1
      else if g.b e = v then 1
      else 1 + nextProbes g n v es
    else 1 + nextProbes g n v es

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem nextProbes_le (g : Graph V E) (n : E → ℕ) (v : V) (es : List E) :
    nextProbes g n v es ≤ es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [nextProbes,List.length_cons]
    split <;> try omega
    split <;> try omega
    split <;> omega

/-- Probe accounting for choosing a splice vertex on the current route. -/
def pickProbes (g : Graph V E) (es : List E) (n : E → ℕ) :
    V → Route V E → ℕ
  | r, [] => nextProbes g n r es
  | r, (_,w)::p => nextProbes g n r es +
    (if (next g n r es).isSome then 0 else pickProbes g es n w p)

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem pickProbes_le (g : Graph V E) (es : List E) (n : E → ℕ) (r : V) (p : Route V E) :
    pickProbes g es n r p ≤ (p.length+1)*es.length := by
  induction p generalizing r with
  | nil => simpa [pickProbes] using nextProbes_le g n r es
  | cons a p ih =>
    obtain ⟨e,w⟩ := a
    simp only [pickProbes,List.length_cons,Nat.succ_mul]
    have h := nextProbes_le g n r es
    split
    · simp [Nat.add_mul]
      omega
    · have h' := ih w
      simp only [Nat.add_mul,one_mul] at h' ⊢
      omega

/-- Probe accounting for the greedy trail, using exactly the same
residual updates and stopping branches. -/
def trailProbes (g : Graph V E) (es : List E) : ℕ → V → (E → ℕ) → ℕ
  | 0, _, _ => 0
  | k+1, v, n => nextProbes g n v es + match next g n v es with
    | none => 0
    | some (e,w) => trailProbes g es k w (dec n e)

omit [Fintype V] [Fintype E] in
theorem trailProbes_le (g : Graph V E) (es : List E) (k : ℕ) (v : V) (n : E → ℕ) :
    trailProbes g es k v n ≤ k*es.length := by
  induction k generalizing v n with
  | zero => simp [trailProbes]
  | succ k ih =>
    simp only [trailProbes,Nat.succ_mul]
    have h := nextProbes_le g n v es
    cases hx : next g n v es with
    | none => simp [hx]; omega
    | some a =>
      obtain ⟨e,w⟩ := a
      simp only [hx]
      have h' := ih w (dec n e)
      omega

/-- Quantitative semantics of the actual complete program. It counts
all edge inspections in selecting vertices and in making each new trail. -/
def completeProbes (g : Graph V E) (es : List E) (r : V) (n : E → ℕ) :
    ℕ → Route V E → ℕ
  | 0, _ => 0
  | k+1, p =>
    let m := residual n p
    pickProbes g es m r p + match pickVertex g es m r p with
    | none => 0
    | some v =>
      let q := trail g es (total m) v m
      trailProbes g es (total m) v m +
        completeProbes g es r n k (splice v q r p)

omit [Fintype V] [Fintype E] in
theorem splice_counts (v : V) (q : Route V E) (r : V) (p : Route V E)
    (hv : v ∈ visits r p) :
    counts (splice v q r p) = counts p + counts q := by
  induction p generalizing r with
  | nil =>
    have he : v = r := mem_singleton.mp hv
    subst r
    simp [splice,counts]
  | cons a p ih =>
    obtain ⟨e,w⟩ := a
    by_cases hr : r = v
    · subst r
      simp [splice,counts_append,add_comm]
    · have hv' : v ∈ visits w p :=
        (mem_insert.mp hv).resolve_left (Ne.symm hr)
      simp [splice,hr,counts,ih w hv',add_assoc]

omit [Fintype V] in
theorem completeProbes_le {g : Graph V E} {es : List E} (hall : ∀ e : E, e ∈ es)
    (r : V) (n : E → ℕ) (k : ℕ) (p : Route V E) (hcount : counts p ≤ n) :
    completeProbes g es r n k p ≤ k * (2*(total n+1)*es.length) := by
  induction k generalizing p with
  | zero => simp [completeProbes]
  | succ k ih =>
    let m := residual n p
    have htot := total_residual_add n p hcount
    have hlen : p.length ≤ total n := by omega
    have hres : total m ≤ total n := by change p.length + total m = total n at htot; omega
    have hp := pickProbes_le g es m r p
    have hp' : pickProbes g es m r p ≤ (total n+1)*es.length :=
      hp.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hlen 1))
    have ht' : ∀ v, trailProbes g es (total m) v m ≤ (total n+1)*es.length :=
      fun v => (trailProbes_le g es (total m) v m).trans
        (Nat.mul_le_mul_right _ (hres.trans (Nat.le_succ _)))
    rw [completeProbes]
    change pickProbes g es m r p + (match pickVertex g es m r p with
      | none => 0
      | some v => trailProbes g es (total m) v m +
        completeProbes g es r n k (splice v (trail g es (total m) v m) r p)) ≤
      (k+1)*(2*(total n+1)*es.length)
    rw [Nat.succ_mul, Nat.mul_assoc]
    cases h : pickVertex g es m r p with
    | none =>
      simp only [Nat.add_zero]
      have hz := Nat.zero_le (k * (2 * ((total n+1)*es.length)))
      omega
    | some v =>
      let q := trail g es (total m) v m
      let s := splice v q r p
      obtain ⟨hv,_⟩ := pick_some r p h
      obtain ⟨_,hqc,_⟩ := trail_spec (g := g) hall (total m) v m le_rfl
      have hsc : counts s ≤ n := by
        intro e
        change counts s e ≤ n e
        rw [show counts s = counts p + counts q from splice_counts v q r p hv]
        have h' := hqc e
        have h'' := congrFun (residual_add n p hcount) e
        change counts p e + m e = n e at h''
        exact (Nat.add_le_add_left h' _).trans_eq h''
      have hr := ih s hsc
      have ht := ht' v
      change pickProbes g es m r p + (trailProbes g es (total m) v m +
        completeProbes g es r n k s) ≤ _ + _
      rw [Nat.mul_assoc] at hr
      omega

def decodeProbes (g : Graph V E) (es : List E) (r : V) (n : E → ℕ) : ℕ :=
  completeProbes g es r n (total n) []

omit [Fintype V] in
theorem decodeProbes_le (g : Graph V E) (es : List E) (r : V) (n : E → ℕ)
    (hall : ∀ e : E, e ∈ es) :
    decodeProbes g es r n ≤ total n * (2*(total n+1)*es.length) :=
  completeProbes_le (g := g) hall r n _ [] (fun _ => Nat.zero_le _)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem total_le_of_bound (n : E → ℕ) (b : ℕ) (h : ∀ e, n e ≤ b) :
    total n ≤ Fintype.card E*b := by
  calc
    _ ≤ ∑ _e : E, b := sum_le_sum (fun e _ => h e)
    _ = _ := by simp

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem mult_le_four (B J F : Finset E) (e : E) : mult B J F e ≤ 4 := by
  unfold mult
  split_ifs <;> omega

/-- For PCTSP the multiplicity is bounded by four, so both the explicit
route length and the number of edge probes are polynomial in m. -/
theorem pctsp_decode_bounds (g : Graph V E) (es : List E) (r : V) (W : Finset V)
    (B J F : Finset E) (d : Tour g r W (mult B J F))
    (hall : ∀ e : E, e ∈ es) (hn : es.Nodup) :
    let m := Fintype.card E
    (decode g es r (mult B J F)).length ≤ 4*m ∧
      decodeProbes g es r (mult B J F) ≤ (4*m)*(2*(4*m+1)*m) := by
  have he : es.length = Fintype.card E := by
    rw [← List.toFinset_card_of_nodup hn]
    congr 1
    ext e
    simp [hall e]
  have hL : total (mult B J F) ≤ 4*Fintype.card E := by
    rw [mul_comm]
    exact total_le_of_bound (mult B J F) 4 (mult_le_four B J F)
  obtain ⟨_,_,_,_,hl⟩ := decode_spec d es hall
  refine ⟨hl.le.trans hL,(decodeProbes_le g es r (mult B J F) hall).trans ?_⟩
  rw [he]
  exact Nat.mul_le_mul hL (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hL 1)))

end PCTSP.ExecutableEulerV8
