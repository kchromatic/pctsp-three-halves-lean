module

public import PCTSP.Closure

@[expose] public section

/-!
# Ordered tours and a sequence of prescribed pairs

A trace lists the successive departures, omitting the final endpoint.
A pause marks a junction without charging an edge. This makes splitting
valid even for consecutive coincident endpoints and for a tour that stays
at the depot. The metric shortcut theorem removes every repeated vertex
while retaining the designated occurrences and all other prizes.
-/

namespace PCTSP.Ordered
open Finset Model

variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {g : Graph V E} {s t u r : V} {U W : Finset V} {m n : E → ℕ} {xs ys req : List V}

inductive Leg (g : Graph V E) : V → V → (E → ℕ) → Prop
  | idle (v) : Leg g v v 0
  | move {a b e} (h : Adj g e a b) : Leg g a b (unitEdge e)

inductive Trace (g : Graph V E) : V → V → List V → (E → ℕ) → Prop
  | nil (s : V) : Trace g s s [] 0
  | cons {s t u : V} {xs : List V} {m n : E → ℕ} (leg : Leg g s t m) (tail : Trace g t u xs n) :
      Trace g s u (s :: xs) (m + n)

/-- An undirected walk for each position in a list of pairs. Neither
the pairs nor their endpoints are required to be distinct. -/
inductive Paths (g : Graph V E) : List (V × V) → Finset V → (E → ℕ) → Prop
  | nil : Paths g [] ∅ 0
  | cons {s t : V} {U W : Finset V} {m n : E → ℕ} {ps : List (V × V)} (walk : Walk g s t U m ∨ Walk g t s U m)
      (tail : Paths g ps W n) : Paths g ((s,t)::ps) (U ∪ W) (m+n)

def chain (s : V) : List V → V → List (V × V)
  | [], t => [(s,t)]
  | a :: as, t => (s,a) :: chain a as t

def cycle (r : V) (req : List V) := chain r req r

omit [DecidableEq V] in
theorem chain_length (s t : V) (req : List V) : (chain s req t).length = req.length + 1 := by
  induction req generalizing s with
  | nil => rfl
  | cons a as ih => simp [chain,ih]

theorem reverse_walk (p : Walk g s t W n) : Walk g t s W n := by
  induction p with
  | stay => exact Walk.stay _
  | @step a b c e D k h tail ih =>
    have h' : Adj g e b a := by
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inr ⟨h₁,h₂⟩
      · exact Or.inl ⟨h₁,h₂⟩
    have hu : D ∪ {b,a} = insert a D := by
      ext v
      by_cases hv : v = b
      · subst v; simp [tail.start]
      · simp [hv,or_comm]
    rw [add_comm,← hu]
    exact ih.append (Walk.one h')

theorem orient (p : Walk g s t W n ∨ Walk g t s W n) : Walk g s t W n := p.elim id reverse_walk

def visited (xs : List V) (t : V) := insert t xs.toFinset

theorem Trace.walk (p : Trace g s t xs n) : Walk g s t (visited xs t) n := by
  induction p with
  | nil => simpa [visited] using Walk.stay (g := g) _
  | @cons a b c ys i j leg tail ih =>
    have he : visited (a :: ys) c = insert a (visited ys c) := by
      ext; simp [visited,or_left_comm]
    rw [he]
    cases leg with
    | idle => rw [insert_eq_of_mem ih.start,zero_add]; exact ih
    | move h => exact Walk.step h ih

theorem trace (p : Walk g s t W n) : ∃ xs, Trace g s t xs n ∧ visited xs t = W := by
  induction p with
  | stay => exact ⟨[], Trace.nil _, by simp [visited]⟩
  | @step a b c e D k h tail ih =>
    obtain ⟨ys,hy,rfl⟩ := ih
    exact ⟨a :: ys, Trace.cons (Leg.move h) hy, by ext; simp [visited,or_left_comm]⟩

omit [DecidableEq V] in
theorem Trace.pause (p : Trace g s t xs n) : Trace g s t (s::xs) n := by
  simpa using Trace.cons (Leg.idle _) p

omit [DecidableEq V] in
theorem Trace.append (p : Trace g s t xs m) (q : Trace g t u ys n) :
    Trace g s u (xs ++ ys) (m+n) := by
  induction p with
  | nil => simpa using q
  | cons leg _ ih => simpa [add_assoc] using Trace.cons leg (ih q)

omit [DecidableEq V] in
theorem Trace.split (p : Trace g s t (xs ++ u::ys) n) :
    ∃ i j, Trace g s u xs i ∧ Trace g u t (u::ys) j ∧ n = i+j := by
  induction xs generalizing s n with
  | nil =>
    cases p with
    | cons h tail => exact ⟨0,_,Trace.nil _,Trace.cons h tail,by rw [zero_add]⟩
  | cons a as ih =>
    cases p with
    | cons h tail =>
      obtain ⟨i,j,h₁,h₂,rfl⟩ := ih tail
      exact ⟨_,j,Trace.cons h h₁,h₂,by rw [add_assoc]⟩

/-- An open walk whose trace contains the designated intermediate visits
as a subsequence. Set the endpoints equal for an ordered closed walk. -/
def Via (g : Graph V E) (s t : V) (req : List V) (W : Finset V) (n : E → ℕ) : Prop :=
  ∃ xs, Trace g s t xs n ∧ req.Sublist xs ∧ visited xs t = W

theorem Via.walk (h : Via g s t req W n) : Walk g s t W n := by
  obtain ⟨xs,p,_,rfl⟩ := h
  exact p.walk

omit [DecidableEq V] in
lemma occurrence (h : (u :: req).Sublist xs) :
    ∃ as bs, xs = as ++ u::bs ∧ req.Sublist bs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    cases h with
    | cons _ h =>
      obtain ⟨as,bs,rfl,hb⟩ := ih h
      exact ⟨a::as,bs,rfl,hb⟩
    | cons_cons _ h => exact ⟨[],xs,rfl,h⟩

lemma visited_append (xs ys : List V) (u t : V) :
    visited (xs ++ u :: ys) t = visited xs u ∪ visited (u::ys) t := by
  ext; simp [visited]

theorem split_walk (h : Via g s t req W n) : Paths g (chain s req t) W n := by
  induction req generalizing s n W with
  | nil =>
    simpa [chain] using Paths.cons (Or.inl h.walk) (Paths.nil (g := g))
  | cons u req ih =>
    obtain ⟨xs,p,hs,rfl⟩ := h
    obtain ⟨as,bs,rfl,hb⟩ := occurrence hs
    obtain ⟨i,j,h₁,h₂,rfl⟩ := p.split
    rw [visited_append]
    exact Paths.cons (Or.inl h₁.walk) (ih ⟨_,h₂,List.Sublist.cons _ hb,rfl⟩)

theorem concatenate (h : Paths g (chain s req t) W n) : Via g s t req W n := by
  induction req generalizing s W n with
  | nil =>
    cases h with
    | cons p tail =>
      cases tail
      obtain ⟨xs,hx,he⟩ := trace (orient p)
      simpa using (show Via g s t [] _ _ from ⟨xs,hx,List.nil_sublist _,he⟩)
  | cons u req ih =>
    cases h with
    | cons p tail =>
      obtain ⟨xs,hx,rfl⟩ := trace (orient p)
      obtain ⟨ys,hy,hs,rfl⟩ := ih tail
      refine ⟨_,hx.append hy.pause,List.sublist_append_of_sublist_right (hs.cons_cons _),?_⟩
      rw [visited_append]
      have h : visited (u::ys) t = visited ys t := by
        have hu : u ∈ visited ys t := hy.walk.start
        have h' : visited (u::ys) t = insert u (visited ys t) := by
          ext; simp [visited,or_left_comm]
        rw [h',insert_eq_of_mem hu]
      rw [h]

/-- Exact, including every individual edge count and the entire visit set. -/
theorem exact_reduction : Via g r r req W n ↔ Paths g (cycle r req) W n :=
  ⟨split_walk,concatenate⟩


/-- Retain all the marked entries of a list, and one representative of
each other value outside the forbidden set. The marked list is distinct. -/
lemma normalize (h : req.Sublist xs) (hd : req.Nodup) (F : Finset V)
    (hf : ∀ a ∈ req, a ∉ F) :
    ∃ ys, ys.Sublist xs ∧ req.Sublist ys ∧ ys.Nodup ∧ ∀ a, a ∈ ys ↔ a ∈ xs ∧ a ∉ F := by
  induction h generalizing F with
  | slnil => exact ⟨[],.slnil,.slnil,by simp,by simp⟩
  | @cons req xs a h ih =>
    obtain ⟨ys,hy,hr,hnd,hmem⟩ := ih hd F hf
    by_cases h : a ∈ F
    · refine ⟨ys,hy.cons _,hr,hnd,?_⟩
      intro b
      by_cases he : b = a
      · subst b; simp [hmem,h]
      · simp [hmem,he]
    by_cases ha : a ∈ ys
    · refine ⟨ys,hy.cons _,hr,hnd,?_⟩
      intro b
      by_cases he : b = a
      · subst b; simp [ha,h]
      · simp [hmem,he]
    · refine ⟨a :: ys,hy.cons_cons _,hr.cons _,List.nodup_cons.mpr ⟨ha,hnd⟩,?_⟩
      intro b
      by_cases he : b = a
      · subst b; simp [h]
      · simp [hmem,he]
  | @cons_cons req xs a h ih =>
    obtain ⟨hnot,hd⟩ := List.nodup_cons.mp hd
    have ha := hf a (by simp)
    have hfr : ∀ b ∈ req, b ∉ insert a F := by
      intro b hb
      have hba : b ≠ a := by rintro rfl; exact hnot hb
      simp [hba,hf b (by simp [hb])]
    obtain ⟨ys,hy,hr,hnd,hmem⟩ := ih hd _ hfr
    refine ⟨a :: ys,hy.cons_cons _,hr.cons_cons _,List.nodup_cons.mpr ⟨by simp [hmem],hnd⟩,?_⟩
    intro b
    by_cases he : b = a
    · subst b; simp [ha]
    · simp [hmem,he]

section Shortcuts
variable [Fintype V] {d : V → V → ℚ} {k : V × V → ℕ}

def travel (d : V → V → ℚ) (n : V × V → ℕ) := cost (pairCost d) (counts n)

omit [DecidableEq V] in
lemma travel_add (d : V → V → ℚ) (m n : V × V → ℕ) :
    travel d (m+n) = travel d m + travel d n := by
  simp [travel,cost,counts,mul_add,sum_add_distrib]

lemma travel_unit (d : V → V → ℚ) (a b : V) :
    travel d (unitEdge (a,b)) = d a b := by
  simp [travel,cost,counts,unitEdge,pairCost]

lemma leg_travel (hm : Split.Metric d) (p : Leg (pairs V) s t k) :
    travel d k = d s t := by
  cases p with
  | idle => simp [travel,cost,counts,hm.self]
  | @move _ e h =>
    rcases e with ⟨u,v⟩
    rw [travel_unit]
    simp [Adj,pairs] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact hm.symm _ _

lemma direct (hm : Split.Metric d) (a b : V) :
    ∃ m, Leg (pairs V) a b m ∧ travel d m = d a b := by
  by_cases h : a = b
  · subst b; exact ⟨_,Leg.idle a,leg_travel hm (Leg.idle _)⟩
  · exact ⟨_,Leg.move (e := (a,b)) (.inl ⟨rfl,rfl⟩),travel_unit _ _ _⟩

/-- Deleting departures and joining the retained points by metric edges
costs no more. The first term pays for the prefix up to the first retained
point, including the case where no departure is retained. -/
theorem shortcut (hm : Split.Metric d) (p : Trace (pairs V) s t xs k) (h : ys.Sublist xs) :
    ∃ m, Trace (pairs V) (ys.headD t) t ys m ∧
      d s (ys.headD t) + travel d m ≤ travel d k := by
  induction h generalizing s k with
  | slnil =>
    cases p
    exact ⟨_,Trace.nil _,by simp [hm.self]⟩
  | @cons ys xs a h ih =>
    cases p with
    | @cons _ b _ _ i j leg tail =>
      obtain ⟨m,hp,hle⟩ := ih tail
      refine ⟨m,hp,?_⟩
      rw [travel_add,leg_travel hm leg]
      linarith [hm.tri a b (ys.headD t)]
  | @cons_cons ys xs a h ih =>
    cases p with
    | @cons _ b _ _ i j leg tail =>
      obtain ⟨m,hp,hle⟩ := ih tail
      obtain ⟨m',hg,hc⟩ := direct hm a (ys.headD t)
      refine ⟨_,Trace.cons hg hp,?_⟩
      rw [travel_add,travel_add,hc,leg_travel hm leg]
      change d a a + _ ≤ _
      rw [hm.self]
      linarith [hm.tri a b (ys.headD t)]

/-- A simple cyclic list beginning at the chosen depot. -/
def Simple (r : V) (req : List V) (W : Finset V) (k : V × V → ℕ) : Prop :=
  ∃ ys, Trace (pairs V) r r (r::ys) k ∧ req.Sublist ys ∧
    (r::ys).Nodup ∧ (r::ys).toFinset = W

omit [Fintype V] in
theorem Simple.paths (h : Simple r req W k) : Paths (pairs V) (cycle r req) W k := by
  obtain ⟨ys,p,hs,_,rfl⟩ := h
  exact exact_reduction.mp ⟨_,p,hs.cons _,by simp [visited]⟩

/-- Reassemble and simplify a family of paths. Every visited vertex is
retained, not just the required vertices. -/
theorem simplify (hm : Split.Metric d) (hd : (r::req).Nodup)
    (h : Paths (pairs V) (cycle r req) W k) :
    ∃ m, Simple r req W m ∧ travel d m ≤ travel d k := by
  obtain ⟨xs,p,hreq,rfl⟩ := exact_reduction.mpr h
  obtain ⟨hr,hd⟩ := List.nodup_cons.mp hd
  obtain ⟨ys,hy,hs,hnd,hmem⟩ := normalize hreq hd {r} (by
    intro a ha; simp; rintro rfl; exact hr ha)
  obtain ⟨m,hp,hc⟩ := shortcut hm p.pause (hy.cons_cons r)
  refine ⟨m,⟨ys,hp,hs,List.nodup_cons.mpr ⟨by simp [hmem],hnd⟩,?_⟩,?_⟩
  · ext v
    by_cases h : v = r <;> simp [visited,hmem,h]
  · simpa [hm.self] using hc

end Shortcuts


section Bounds
variable [Fintype V] {d : V → V → ℚ} {π : V → ℚ} {α ε : ℚ} {h : ℕ}

/-- A returned candidate is compared with every feasible integral
solution. The penalty is assessed once on the union of the visits. -/
def Bound (d : V → V → ℚ) (π : V → ℚ) (α : ℚ)
    (P : Finset V → (V × V → ℕ) → Prop) : Prop :=
  ∃ W m, P W m ∧ ∀ U n, P U n →
    value (pairCost d) π W m ≤ α * value (pairCost d) π U n

lemma value_le_of_travel {n m : V × V → ℕ} (ht : travel d m ≤ travel d n)
    (π : V → ℚ) (W : Finset V) :
    value (pairCost d) π W m ≤ value (pairCost d) π W n := add_le_add ht le_rfl

/-- This includes equality of optima at α = 1. -/
theorem bound_iff (hm : Split.Metric d) (hd : (r::req).Nodup) (ha : 0 ≤ α) :
    Bound d π α (Paths (pairs V) (cycle r req)) ↔ Bound d π α (Simple r req) := by
  constructor
  · rintro ⟨W,m,p,hb⟩
    obtain ⟨k,hk,hc⟩ := simplify hm hd p
    exact ⟨W,k,hk,fun U n h => (value_le_of_travel hc π W).trans (hb U n h.paths)⟩
  · rintro ⟨W,m,p,hb⟩
    refine ⟨W,m,p.paths,?_⟩
    intro U n h
    obtain ⟨k,hk,hc⟩ := simplify hm hd h
    exact (hb U k hk).trans (mul_le_mul_of_nonneg_left (value_le_of_travel hc π U) ha)

/-- Black-box use of the prescribed-pair guarantee. There is no pair
disjointness, neither between consecutive pairs nor globally. -/
theorem of_paths (hm : Split.Metric d) (hd : (r::req).Nodup) (ha : 0 ≤ α)
    (hh : (r::req).length ≤ h)
    (route : ∀ ps : List (V × V), ps.length ≤ h →
      Bound d π α (Paths (pairs V) ps)) :
    Bound d π α (Simple r req) := by
  apply (bound_iff hm hd ha).mp
  apply route
  simpa [cycle,chain_length] using hh

omit [DecidableEq V] [Fintype V] in
theorem loss (ε : ℚ) : 3/2 - ε^3/24 + ε^3/72 = 3/2 - ε^3/36 := by ring

/-- The arithmetic and ordered-visit application of Li's transfer with
the specified total loss. The multipath result itself is an input. -/
theorem ordered_transfer (hm : Split.Metric d) (hd : (r::req).Nodup)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hh : (r::req).length ≤ h)
    (li : ∀ κ : ℚ, 0 < κ → ∀ ps : List (V × V), ps.length ≤ h →
      Bound d π (3/2 - ε^3/24 + κ) (Paths (pairs V) ps)) :
    Bound d π (3/2 - ε^3/36) (Simple r req) := by
  have hc : ε^3 ≤ (1 : ℚ)^3 := pow_le_pow_left₀ he.le (by linarith) _
  have hli := li (ε^3/72) (by positivity)
  rw [loss] at hli
  exact of_paths hm hd (by linarith) hh hli

end Bounds

end PCTSP.Ordered
