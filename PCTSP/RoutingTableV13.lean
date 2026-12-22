module

public import PCTSP.RoutingPrefixV13
public import PCTSP.RoutingCompactV13

@[expose] public section

/-! Explicit tables. Each row is a prefix and an ordered list of terminal
pairs. The preceding table is materialized once per relaxation round. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}
variable {ps qs rs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}
variable {π : V → ℚ} {ρ δ : ℚ}
variable {j u m : V × V → ℕ} {a b x y : V} {e : V × V} {A X : Finset V}
variable {I B : Finset V} {h k : ℕ} {β : ℚ} {cities : List V}

abbrev Key (V : Type) := Finset V × List (V × V)
abbrev Entry (V : Type) [DecidableEq V] := (r : Key V) × Answer r.2
abbrev Rows (V : Type) [DecidableEq V] := Finset V → (ps : List (V × V)) → Answer ps

def table (keys : List (Key V)) (f : Rows V) : List (Entry V) :=
  keys.map fun p => ⟨p,f p.1 p.2⟩

def lookup (D : Finset V) (ps : List (V × V)) : List (Entry V) → Answer ps
  | [] => directAnswer ps
  | ⟨r,a⟩::xs => if h : r = (D,ps) then cast (congrArg (fun t : Key V => Answer t.2) h) a else lookup D ps xs

theorem read_row {D : Finset V} {keys : List (Key V)} (f : Rows V)
    (hp : (D,ps) ∈ keys) : lookup D ps (table keys f) = f D ps := by
  induction keys with
  | nil => simp at hp
  | cons r keys ih =>
    by_cases h : r = (D,ps)
    · subst r
      simp [lookup,table]
    · simp only [table,List.map_cons,lookup,dite_eq_right h]
      exact ih ((List.mem_cons.mp hp).resolve_left (Ne.symm h))

def masks (cities : List V) (d : V → V → ℚ) (s : V) :=
  univ :: cities.map (ball d s)

def keys (cities : List V) (d : V → V → ℚ) (s : V) (width : ℕ) :=
  (masks cities d s).product (words (cities.product cities) width)

theorem key_mem (hall : ∀ x, x ∈ cities) (ha : A ∈ masks cities d s)
    (hl : ps.length ≤ k) : (A,ps) ∈ keys cities d s k :=
  List.mem_product.mpr ⟨ha,mem_words (by simp [hall]) hl⟩

theorem mask_mem (hall : ∀ x, x ∈ cities) (ha : Small d s m h A) :
    A ∈ masks cities d s := by
  obtain ⟨t,rfl⟩ := ha.1
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hall _))

theorem mask_inter (ha : A ∈ masks cities d s) (hb : B ∈ masks cities d s) :
    A ∩ B ∈ masks cities d s := by
  have ha' := ha
  have hb' := hb
  rcases List.mem_cons.mp ha with rfl|ha
  · simpa
  rcases List.mem_cons.mp hb with rfl|hb
  · simpa
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  rcases le_total (d s x) (d s y) with h|h
  · have h' : ball d s x ⊆ ball d s y :=
      fun _ hv => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hv).2 h⟩
    rwa [inter_eq_left.mpr h']
  · have h' : ball d s y ⊆ ball d s x :=
      fun _ hv => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hv).2 h⟩
    rwa [inter_eq_right.mpr h']

theorem restrict_inter (π : V → ℚ) (A B : Finset V) :
    restrictTo π (A ∩ B) = restrictTo (restrictTo π A) B := by
  funext x
  by_cases h : x ∈ B <;> simp [restrictTo,h]

def trial (π : V → ℚ) (S : Solver V) (prev : List (Entry V)) (D A : Finset V)
    (z : Plan ps) : Answer ps :=
  splice z.ok (lookup (D ∩ A) z.l prev) (S (restrictTo (restrictTo π D) Aᶜ) z.r)

def update (cities : List V) (d : V → V → ℚ) (s : V) (w : ℕ) (S : Solver V)
    (π : V → ℚ) (prev : List (Entry V)) : Rows V := fun D ps =>
  best d (restrictTo π D) (S (restrictTo π D) ps)
    ((masks cities d s).flatMap fun A =>
      (plans cities w ps).map (trial π S prev D A))

def rounds (cities : List V) (d : V → V → ℚ) (s : V) (w : ℕ) (S : Solver V)
    (π : V → ℚ) : ℕ → List (Entry V)
  | 0 => table (keys cities d s w) (fun D ps => compact (S (restrictTo π D) ps))
  | i+1 => table (keys cities d s w)
      (fun D ps => compact (update cities d s w S π (rounds cities d s w S π i) D ps))

def cell (cities : List V) (d : V → V → ℚ) (s : V) (w : ℕ) (S : Solver V)
    (π : V → ℚ) (i : ℕ) (D : Finset V) (ps : List (V × V)) : Answer ps :=
  lookup D ps (rounds cities d s w S π i)


variable {S : Solver V} {D : Finset V} {w i : ℕ}

theorem cell_default (hall : ∀ x, x ∈ cities) (hm : Split.Metric d) (hd : D ∈ masks cities d s)
    (hl : ps.length ≤ w) :
    score d (restrictTo π D) (cell cities d s w S π i D ps) ≤
      score d (restrictTo π D) (S (restrictTo π D) ps) := by
  cases i with
  | zero =>
    rw [cell,rounds,read_row _ (key_mem hall hd hl)]
    exact compact_le hm _
  | succ i =>
    rw [cell,rounds,read_row _ (key_mem hall hd hl)]
    apply (compact_le hm _).trans
    exact best_le _ _ _ (Or.inl rfl)

theorem cell_split (hm : Split.Metric d) (hall : ∀ x, x ∈ cities) (hn : ∀ x, 0 ≤ π x)
    (hd : D ∈ masks cities d s) (ha : A ∈ masks cities d s)
    (hl : ps.length ≤ w) (z : Weave ps qs rs j) (hz : qs.length + rs.length ≤ w) :
    score d (restrictTo π D) (cell cities d s w S π (i+1) D ps) ≤
      score d (restrictTo π (D ∩ A)) (cell cities d s w S π i (D ∩ A) qs) +
        score d (restrictTo (restrictTo π D) Aᶜ) (S (restrictTo (restrictTo π D) Aᶜ) rs) + travel d j := by
  rw [cell,rounds,read_row _ (key_mem hall hd hl),update]
  apply (compact_le hm _).trans
  refine (best_le _ _ _ (Or.inr (List.mem_flatMap.mpr ⟨A,ha,
    List.mem_map_of_mem (mem_plans hall z hz)⟩))).trans ?_
  rw [restrict_inter]
  exact splice_le (restrict_nn hn D) A z _ _

end PCTSP.RoutingReduction
