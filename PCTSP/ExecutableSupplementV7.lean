module

public import PCTSP.GrowthV6

@[expose] public section

/-! A deterministic finite threshold distribution and a supplied-scan
interface for the missing-parity supplement. No discounted-join LP is
needed to construct the comparator once a fractional PCTSP point is given. -/
namespace PCTSP.ExecutableSupplementV7
open Finset First

/-- The right endpoint support has at most one more point than vertices. -/
def thresholdSet {V : Type} [Fintype V] (y : V → ℚ) : Finset ℚ :=
  insert 1 (univ.image y)

theorem threshold_count {V : Type} [Fintype V] (y : V → ℚ) :
    (thresholdSet y).card ≤ Fintype.card V + 1 := by
  unfold thresholdSet
  exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

/-- At each step, scan the finite set of endpoints for the smallest
endpoint strictly above a; give it the length of the interval since a.
The fuel is the number of endpoints. -/
def weights (Q : Finset ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 0
  | n+1, a, t =>
    let A := Q.filter (a < ·)
    if h : A.Nonempty then
      let m := A.min' h
      (if m = t then m-a else 0) + weights Q n m t
    else 0

def thresholdWeight {V : Type} [Fintype V] (y : V → ℚ) (t : ℚ) : ℚ :=
  weights (thresholdSet y) (thresholdSet y).card 0 t

/-- Correctness of the deterministic threshold calculation. -/
theorem weights_spec (Q : Finset ℚ) (h1 : 1 ∈ Q) (hQ : ∀ t ∈ Q, t ≤ 1)
    (n : ℕ) (a : ℚ) (ha : a ≤ 1) (size : (Q.filter (a < ·)).card ≤ n) :
    (∀ t, 0 ≤ weights Q n a t) ∧ (∀ t, t ≤ a → weights Q n a t = 0) ∧
      (∑ t ∈ Q, weights Q n a t) = 1 - a ∧
      ∀ b ∈ Q, a ≤ b → (∑ t ∈ Q, if b < t then weights Q n a t else 0) = 1 - b := by
  induction n generalizing a with
  | zero =>
    have he : a = 1 := by
      by_contra he
      have h : (Q.filter (a < ·)).Nonempty := ⟨1, mem_filter.mpr ⟨h1, lt_of_le_of_ne ha he⟩⟩
      exact (not_le_of_gt (card_pos.mpr h)) size
    subst a
    refine ⟨fun _ => le_rfl, fun _ _ => rfl, by simp [weights], fun b hb h => ?_⟩
    simp [weights, le_antisymm (hQ b hb) h]
  | succ n ih =>
    rcases ha.eq_or_lt with he | hl
    · subst a
      have hz : ¬ (Q.filter ((1 : ℚ) < ·)).Nonempty := by
        rintro ⟨t, ht⟩
        exact (not_lt_of_ge (hQ t (mem_filter.mp ht).1)) (mem_filter.mp ht).2
      refine ⟨fun t => by simp [weights, hz], fun t _ => by simp [weights, hz],
        by simp [weights,hz], fun b hb h => ?_⟩
      simp [weights, hz, le_antisymm (hQ b hb) h]
    let A := Q.filter (a < ·)
    have hA : A.Nonempty := ⟨1, mem_filter.mpr ⟨h1, hl⟩⟩
    let m := A.min' hA
    obtain ⟨hm, ham⟩ := mem_filter.mp (A.min'_mem hA)
    change m ∈ Q at hm
    change a < m at ham
    have small : (Q.filter (m < ·)).card ≤ n := by
      have hsub : Q.filter (m < ·) ⊂ A := by
        refine ⟨fun t ht => ?_, fun h => ?_⟩
        · obtain ⟨htQ, hmt⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨htQ, lt_trans ham hmt⟩
        · exact lt_irrefl m (mem_filter.mp (h (A.min'_mem hA))).2
      exact Nat.le_of_lt_succ (lt_of_lt_of_le (card_lt_card hsub) size)
    obtain ⟨hw, hw0, hw1, hw2⟩ := ih m (hQ m hm) small
    have expand (t : ℚ) : weights Q (n+1) a t =
        (if m = t then m-a else 0) + weights Q n m t := by
      change (if h : A.Nonempty then
        (if A.min' h = t then A.min' h-a else 0) + weights Q n (A.min' h) t else 0) = _
      rw [dif_pos hA]
    have low (t : ℚ) (ht : t ≤ a) : weights Q (n+1) a t = 0 := by
      have ht' : t < m := lt_of_le_of_lt ht ham
      rw [expand]
      simp [ne_of_gt ht', hw0 t ht'.le]
    have total : (∑ t ∈ Q, weights Q (n+1) a t) = 1 - a := by
      simp only [expand, sum_add_distrib, sum_ite_eq, ite_eq_left hm, hw1]
      ring
    refine ⟨fun t => ?_, low, total, fun b hb hab => ?_⟩
    · rw [expand]
      apply add_nonneg _ (hw t)
      split
      · exact sub_nonneg.mpr ham.le
      · exact le_rfl
    rcases hab.eq_or_lt with h | h
    · subst b
      rw [← total]
      exact sum_congr rfl fun t _ => by
        split
        · rfl
        · exact (low t (by linarith)).symm
    have hmb : m ≤ b := A.min'_le b (mem_filter.mpr ⟨hb, h⟩)
    rw [← hw2 b hb hmb]
    refine sum_congr rfl fun t _ => ?_
    by_cases hbt : b < t
    · rw [expand]
      simp [hbt, ne_of_lt (lt_of_le_of_lt hmb hbt)]
    · simp [hbt]

theorem thresholds_spec {V : Type} [Fintype V] (y : V → ℚ)
    (lo : ∀ v, 0 ≤ y v) (hi : ∀ v, y v ≤ 1) :
    (∀ t ∈ thresholdSet y, t ≤ 1) ∧ (∀ t, 0 ≤ thresholdWeight y t) ∧
      (∑ t ∈ thresholdSet y, thresholdWeight y t) = 1 ∧
      ∀ v, (∑ t ∈ thresholdSet y, if y v < t then thresholdWeight y t else 0) = 1-y v := by
  let Q := thresholdSet y
  have hQ (t : ℚ) (ht : t ∈ Q) : t ≤ 1 := by
    change t ∈ insert 1 (univ.image y) at ht
    rcases mem_insert.mp ht with rfl | h
    · exact le_rfl
    obtain ⟨v, _, rfl⟩ := mem_image.mp h
    exact hi v
  obtain ⟨hw, _, hw1, hw2⟩ := weights_spec Q (mem_insert_self _ _) hQ Q.card 0
    (by norm_num) (card_filter_le _ _)
  exact ⟨hQ, hw, by simpa [thresholdWeight,Q] using hw1,
    fun v => hw2 (y v) (mem_insert_of_mem (mem_image_of_mem y (mem_univ v))) (lo v)⟩

section Supplement
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {r : V} {c x : E → ℚ} {β y : V → ℚ}
    {K T : Finset V} {B : Finset E}

/-- The actual weighted average once per-threshold copies are supplied. -/
def supplement (y : V → ℚ) (pick : ℚ → Finset E) : E → ℚ :=
  First.mix (thresholdSet y) (thresholdWeight y) pick

/-- Functional version of the entire supplement theorem, including its
undirected growth-charge bound. The only supplied discrete outputs are copies
for each threshold, with the same correctness requirements as in v6. -/
theorem supplement_spec (a : First.Trace g r c β K T B)
    (hx : ∀ e, 0 ≤ x e) (hy0 : ∀ v, 0 ≤ y v)
    (hy1 : ∀ v, y v ≤ 1) (hyr : y r = 1)
    (hcut : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ mass x (g.cut S))
    (pick : ℚ → Finset E)
    (hp : ∀ t ∈ thresholdSet y,
        ∃ p : First.Copies a (First.marks K y t), p.I = pick t) :
    let u := supplement y pick
    (∀ e, 0 ≤ u e) ∧ (∀ e ∉ B, u e = 0) ∧
      (∀ S : Finset V, r ∉ S → oddCut T S →
        1 ≤ mass (fun e => x e / 2 + u e) (g.cut S)) ∧
      (∑ e ∈ B, c e) + cost c u ≤ cost c x +
        ∑ v, if v ∈ K then 4 * (1 - y v) * β v else -(2 * y v * β v) := by
  obtain ⟨hQ, hw, htotal, htail⟩ := thresholds_spec y hy0 hy1
  have hi (t : ℚ) (ht : t ∈ thresholdSet y) : pick t ⊆ B ∧
      (∀ S : Finset V, Disjoint (First.marks K y t) S →
        (pick t ∩ g.cut S).card % 2 = (T ∩ S).card % 2) ∧
      (∑ e ∈ B, c e) + (∑ e ∈ pick t, c e) ≤ ∑ v, a.debit v * First.rate K y t v := by
    obtain ⟨p, he⟩ := hp t ht
    have hr : r ∈ First.marks K y t := mem_filter.mpr ⟨a.root,by rw [hyr]; exact hQ t ht⟩
    rw [← he]
    exact ⟨p.sub, p.parity, GrowthV6.per_threshold a p hr⟩
  dsimp only [supplement]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    exact sum_nonneg fun t _ => by split <;> [exact hw t; exact le_rfl]
  · intro e he
    exact sum_eq_zero fun t ht => ite_eq_right (fun h => he ((hi t ht).1 h))
  · exact First.cover hcut hw htail fun t ht => (hi t ht).2.1
  · refine le_trans (First.meanCost a.debit hw htotal htail
      (fun t ht => (hi t ht).2.2)) ?_
    refine le_trans ?_ (add_le_add (First.weightedLoad a hx hcut) le_rfl)
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases hv : v ∈ K
    · rw [ite_eq_left hv,ite_eq_left hv]
      have hbudget : a.debit v ≤ β v := a.budget v
      have hh := mul_le_mul_of_nonneg_left hbudget (sub_nonneg.mpr (hy1 v))
      linarith
    · have hbudget : a.debit v = β v := a.spent v hv
      rw [ite_eq_right hv,ite_eq_right hv,hbudget]
      exact le_of_eq (by ring)
end Supplement

section Paths
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {F : Finset E}

/-- A concrete edge-list witness for undirected reachability. -/
inductive Path (g : Graph V E) (F : Finset E) : V → V → List E → Prop
  | refl (v : V) : Path g F v v []
  | step {v u w : V} {e : E} {es : List E} (he : e ∈ F)
      (edge : (g.a e = v ∧ g.b e = u) ∨ (g.a e = u ∧ g.b e = v))
      (rest : Path g F u w es) : Path g F v w (e :: es)

/-- Update a finite edge set by symmetric difference with a singleton. -/
def flip (I : Finset E) (e : E) := if e ∈ I then I.erase e else insert e I

omit [Fintype E] in
private theorem flip_subset {I F : Finset E} {e : E} (h : I ⊆ F) (he : e ∈ F) :
    flip I e ⊆ F := by
  unfold flip
  split
  · exact Subset.trans (erase_subset _ _) h
  · exact insert_subset he h

omit [Fintype E] in
private theorem flip_mod (I D : Finset E) (e : E) :
    (flip I e ∩ D).card % 2 = ((I ∩ D).card + if e ∈ D then 1 else 0) % 2 := by
  by_cases hd : e ∈ D
  · rw [ite_eq_left hd]
    by_cases h : e ∈ I
    · have h' : (flip I e ∩ D) = (I ∩ D).erase e := by
        ext f
        simp [flip, h, and_assoc]
      rw [h']
      have := card_erase_add_one (mem_inter.mpr ⟨h, hd⟩)
      omega
    · have h' : (flip I e ∩ D) = insert e (I ∩ D) := by
        ext f
        by_cases hf : f = e <;> simp [flip, h, hf, hd]
      rw [h', card_insert_of_notMem (by simp [h])]
  · have h' : flip I e ∩ D = I ∩ D := by
      ext f
      by_cases hf : f = e <;> by_cases he : e ∈ I <;> simp [flip, hf, he, hd]
    simp [hd, h']

def togglePath (I : Finset E) : List E → Finset E
  | [] => I
  | e :: es => togglePath (flip I e) es

theorem togglePath_spec {v w : V} {es : List E} {I : Finset E}
    (path : Path g F v w es) (h : I ⊆ F) :
    togglePath I es ⊆ F ∧ ∀ S : Finset V, w ∉ S →
      (togglePath I es ∩ g.cut S).card % 2 =
        ((I ∩ g.cut S).card + if v ∈ S then 1 else 0) % 2 := by
  induction path generalizing I with
  | refl v => exact ⟨h, fun S hs => by simp [togglePath, hs]⟩
  | @step v u w e es he edge _ ih =>
    obtain ⟨hJ, hcut⟩ := ih (flip_subset h he)
    refine ⟨hJ, fun S hs => ?_⟩
    rw [togglePath, hcut S hs]
    have hflip := flip_mod I (g.cut S) e
    have hc : e ∈ g.cut S ↔ (v ∈ S ∧ u ∉ S) ∨ (u ∈ S ∧ v ∉ S) := by
      rcases edge with ⟨hv, hu⟩ | ⟨hu, hv⟩ <;> simp [Graph.cut, hv, hu, or_comm]
    by_cases hv : v ∈ S <;> by_cases hu : u ∈ S <;>
      simp only [hc, hv, hu, not_true_eq_false, not_false_eq_true,
        and_true, true_and, false_and, and_false, or_false, or_true, ite_true, ite_false] at hflip ⊢ <;>
      omega

/-- Fold the toggling operator over an explicitly enumerated terminal set. -/
def toggleAll (paths : V → List E) : List V → Finset E
  | [] => ∅
  | v :: tail => togglePath (toggleAll paths tail) (paths v)

theorem toggleAll_spec (R : Finset V) (term : List V) (paths : V → List E) (dest : V → V)
    (hn : term.Nodup) (hp : ∀ v ∈ term, dest v ∈ R ∧ Path g F v (dest v) (paths v)) :
    toggleAll paths term ⊆ F ∧ ∀ S : Finset V, Disjoint R S →
      (toggleAll paths term ∩ g.cut S).card % 2 = (term.toFinset ∩ S).card % 2 := by
  induction term with
  | nil => exact ⟨empty_subset _, fun S _ => by simp [toggleAll]⟩
  | cons v tail ih =>
    obtain ⟨hv, ht⟩ := List.nodup_cons.mp hn
    obtain ⟨hI, parity⟩ := ih ht (fun u hu => hp u (List.mem_cons_of_mem _ hu))
    obtain ⟨hw, path⟩ := hp v List.mem_cons_self
    obtain ⟨hJ, toggle⟩ := togglePath_spec path hI
    refine ⟨hJ, fun S hs => ?_⟩
    rw [toggleAll, toggle S (disjoint_left.mp hs hw), List.toFinset_cons]
    have hp := parity S hs
    have hv' : v ∉ tail.toFinset := by simpa using hv
    by_cases h : v ∈ S
    · have h' : insert v tail.toFinset ∩ S = insert v (tail.toFinset ∩ S) := by
        ext u
        by_cases hu : u = v <;> simp [hu, h]
      rw [h', card_insert_of_notMem (by simp [hv']), ite_eq_left h]
      omega
    · have h' : insert v tail.toFinset ∩ S = tail.toFinset ∩ S := by
        ext u
        by_cases hu : u = v <;> simp [hu, h]
      rw [h', ite_eq_right h, add_zero, hp]

variable [Fintype V] {r : V} {c : E → ℚ} {β : V → ℚ}
    {K R T : Finset V} {B : Finset E}

/-- Compute the parity copy set from supplied rooted rescan and path data. -/
def copiesFromPaths (a : First.Trace g r c β K T B)
    (f : First.Rescan g a.fam K R B) (term : List V) (paths : V → List E) (dest : V → V)
    (hn : term.Nodup) (ht : term.toFinset = T)
    (hp : ∀ v ∈ term, dest v ∈ R ∧ Path g f.F v (dest v) (paths v)) : First.Copies a R :=
  let cert := toggleAll_spec R term paths dest hn hp
  ⟨toggleAll paths term, f.head, Subset.trans cert.1 f.sub,
    fun e he => f.ends e (cert.1 he),
    fun C hC => le_trans (enter_mono cert.1) (f.one C hC),
    fun C hC h => Nat.eq_zero_of_le_zero (le_trans (enter_mono cert.1) (f.zero C hC h).le),
    fun C hC => by rw [← ht]; exact cert.2 C hC⟩

end Paths
section Finder
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (F : Finset E)

abbrev Route (V E : Type) := V × List E
abbrev Table (V E : Type) := List (V × Route V E)

/-- The lookup table is explicitly a list, not a recursively evaluated
function. A layer thus materializes all routes from the preceding layer. -/
def lookup (v : V) : Table V E → Option (Route V E)
  | [] => none
  | (u,p) :: t => if v = u then some p else lookup v t

/-- Build a table from a finite vertex enumeration and a route generator. -/
def tabulate (f : V → Option (Route V E)) : List V → Table V E
  | [] => []
  | v :: tail => match f v with
    | none => tabulate f tail
    | some p => (v,p) :: tabulate f tail

omit [DecidableEq E] [Fintype E] in
theorem lookup_tabulate (v : V) (vs : List V) (f : V → Option (Route V E)) :
    lookup v (tabulate f vs) = if v ∈ vs then f v else none := by
  induction vs with
  | nil => simp [lookup, tabulate]
  | cons u us ih =>
    by_cases h : v = u
    · subst u
      cases hf : f v with
      | none => simp [tabulate, hf, ih]
      | some p => simp [tabulate, hf, lookup]
    · cases hf : f u with
      | none => simp [tabulate, hf, ih, h]
      | some p => simp [tabulate, hf, lookup, h, ih]

/-- Prepend an incident edge if a route from its other end is available. -/
def probe (f : V → Option (Route V E)) (v : V) (e : E) : Option (Route V E) :=
  if e ∈ F then
    if g.a e = v then (f (g.b e)).map (fun p => (p.1,e :: p.2))
    else if g.b e = v then (f (g.a e)).map (fun p => (p.1,e :: p.2))
    else none
  else none

omit [Fintype E] in
private theorem probe_spec {R : Finset V} {f : V → Option (Route V E)}
    {n : ℕ} (sound : ∀ u w p, f u = some (w,p) → w ∈ R ∧ Path g F u w p ∧ p.length ≤ n)
    {v w : V} {e : E} {p : List E} (h : probe g F f v e = some (w,p)) :
    w ∈ R ∧ Path g F v w p ∧ p.length ≤ n+1 := by
  unfold probe at h
  split at h
  next he =>
    split at h
    next ha =>
      cases hs : f (g.b e) with
      | none => simp [hs] at h
      | some pr =>
        obtain ⟨u,es⟩ := pr
        simp [hs] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hw,hpath,hn⟩ := sound _ _ _ hs
        exact ⟨hw,Path.step he (Or.inl ⟨ha,rfl⟩) hpath,by simp; omega⟩
    next ha =>
      split at h
      next hb =>
        cases hs : f (g.a e) with
        | none => simp [hs] at h
        | some pr =>
          obtain ⟨u,es⟩ := pr
          simp [hs] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨hw,hpath,hn⟩ := sound _ _ _ hs
          exact ⟨hw,Path.step he (Or.inr ⟨rfl,hb⟩) hpath,by simp; omega⟩
      next hb => simp at h
  next he => simp at h

omit [Fintype E] in
private theorem probe_complete {v u : V} {e : E} {f : V → Option (Route V E)}
    (he : e ∈ F) (edge : (g.a e = v ∧ g.b e = u) ∨ (g.a e = u ∧ g.b e = v))
    (h : (f u).isSome) : (probe g F f v e).isSome := by
  rcases edge with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simpa [probe,he,ha,hb] using h
  · by_cases hev : u = v
    · subst u; simpa [probe,he,hev,hb] using h
    · simp [probe,he,ha,hb,hev,h]

/-- Search a given enumeration for its first successful probe. -/
def search (f : V → Option (Route V E)) (v : V) : List E → Option (Route V E)
  | [] => none
  | e :: tail => match probe g F f v e with
    | none => search f v tail
    | some p => some p

omit [Fintype E] in
private theorem search_spec {R : Finset V} {f : V → Option (Route V E)}
    {n : ℕ} (sound : ∀ u w p, f u = some (w,p) → w ∈ R ∧ Path g F u w p ∧ p.length ≤ n)
    {v w : V} {p : List E} (es : List E) (h : search g F f v es = some (w,p)) :
    w ∈ R ∧ Path g F v w p ∧ p.length ≤ n+1 := by
  induction es with
  | nil => simp [search] at h
  | cons e tail ih =>
    cases hp : probe g F f v e with
    | none => exact ih (by simpa [search,hp] using h)
    | some q =>
      have hp' : q = (w,p) := by simpa [search,hp] using h
      exact probe_spec g F sound (hp' ▸ hp)

omit [Fintype E] in
private theorem search_complete {v : V} {f : V → Option (Route V E)} {e : E}
    {es : List E} (he : e ∈ es) (h : (probe g F f v e).isSome) :
    (search g F f v es).isSome := by
  induction es with
  | nil => simp at he
  | cons e' es ih =>
    cases hp : probe g F f v e' with
    | none =>
      rcases List.mem_cons.mp he with rfl | he
      · simp [hp] at h
      · simpa [search,hp] using ih he
    | some q => simp [search,hp]

/-- Preserve old routes, and otherwise find a new route across one edge. -/
def extend (es : List E) (f : V → Option (Route V E)) (v : V) : Option (Route V E) :=
  match f v with
  | some p => some p
  | none => search g F f v es

omit [Fintype E] in
private theorem extend_spec {R : Finset V} {f : V → Option (Route V E)}
    {n : ℕ} (sound : ∀ u w p, f u = some (w,p) → w ∈ R ∧ Path g F u w p ∧ p.length ≤ n)
    {v w : V} {p : List E} (es : List E) (h : extend g F es f v = some (w,p)) :
    w ∈ R ∧ Path g F v w p ∧ p.length ≤ n+1 := by
  cases hp : f v with
  | none => exact search_spec g F sound es (by simpa [extend,hp] using h)
  | some q =>
    have hp' : q = (w,p) := by simpa [extend,hp] using h
    obtain ⟨hw,hr,hl⟩ := sound _ _ _ (hp' ▸ hp)
    exact ⟨hw,hr,by omega⟩

omit [Fintype E] in
private theorem extend_mono {f : V → Option (Route V E)} {v : V} (es : List E)
    (h : (f v).isSome) : (extend g F es f v).isSome := by
  cases hp : f v <;> simp [extend,hp] at h ⊢

omit [Fintype E] in
private theorem extend_complete {f : V → Option (Route V E)} {v u : V} {e : E}
    {es : List E} (he : e ∈ es) (hf : e ∈ F)
    (edge : (g.a e = v ∧ g.b e = u) ∨ (g.a e = u ∧ g.b e = v))
    (h : (f u).isSome) : (extend g F es f v).isSome := by
  cases hp : f v with
  | none => exact (by simpa [extend,hp] using search_complete g F he (probe_complete g F hf edge h))
  | some q => simp [extend,hp]

/-- The table after n synchronous breadth-first layers. The first layer
contains exactly the roots from the vertex enumeration. Each additional
layer scans at most one edge list at each vertex. -/
def routes (R : Finset V) (vs : List V) (es : List E) : ℕ → Table V E
  | 0 => tabulate (fun v => if v ∈ R then some (v,[]) else none) vs
  | n+1 => let prev := routes R vs es n
    tabulate (extend g F es (fun v => lookup v prev)) vs

omit [Fintype E] in
theorem routes_sound (R : Finset V) (vs : List V) (es : List E) (n : ℕ) {v w : V} {p : List E}
    (h : lookup v (routes g F R vs es n) = some (w,p)) :
    w ∈ R ∧ Path g F v w p ∧ p.length ≤ n := by
  induction n generalizing v w p with
  | zero =>
    rw [routes,lookup_tabulate] at h
    split at h
    next hv =>
      split at h
      next hR =>
        simp at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨hR,Path.refl v,by simp⟩
      next => simp at h
    next => simp at h
  | succ n ih =>
    rw [routes,lookup_tabulate] at h
    split at h
    next hv => exact extend_spec g F (fun _ _ _ hh => ih hh) es h
    next => simp at h

variable [Fintype V]

/-- Vertices holding a route after n layers. This set is used only in
the completeness proof, not in evaluation of the route generator. -/
def seen (R : Finset V) (vs : List V) (es : List E) (n : ℕ) : Finset V :=
  univ.filter (fun v => (lookup v (routes g F R vs es n)).isSome)

omit [Fintype E] in
theorem mem_seen (R : Finset V) (vs : List V) (es : List E) (n : ℕ) (v : V) :
    v ∈ seen g F R vs es n ↔ (lookup v (routes g F R vs es n)).isSome := by simp [seen]

variable {R : Finset V} {vs : List V} {es : List E}

omit [Fintype E] in
private theorem seen_root (hv : ∀ v, v ∈ vs) {v : V} (hr : v ∈ R) :
    v ∈ seen g F R vs es 0 := by
  rw [mem_seen,routes,lookup_tabulate,ite_eq_left (hv v),ite_eq_left hr]
  rfl

omit [Fintype E] in
private theorem seen_mono_next (hv : ∀ v, v ∈ vs) (n : ℕ) :
    seen g F R vs es n ⊆ seen g F R vs es (n+1) := by
  intro v h
  rw [mem_seen,routes,lookup_tabulate,ite_eq_left (hv v)]
  exact extend_mono g F es ((mem_seen g F R vs es n v).mp h)

omit [Fintype E] in
private theorem seen_mono (hv : ∀ v, v ∈ vs) {a b : ℕ} (h : a ≤ b) :
    seen g F R vs es a ⊆ seen g F R vs es b := by
  induction h with
  | refl => exact Subset.rfl
  | step h ih => exact Subset.trans ih (seen_mono_next g F hv _)

omit [Fintype E] in
private theorem seen_step (hv : ∀ v, v ∈ vs) (hedges : ∀ e ∈ F, e ∈ es)
    {n : ℕ} {u v : V} {e : E} (he : e ∈ F)
    (edge : (g.a e = v ∧ g.b e = u) ∨ (g.a e = u ∧ g.b e = v))
    (h : u ∈ seen g F R vs es n) : v ∈ seen g F R vs es (n+1) := by
  rw [mem_seen,routes,lookup_tabulate,ite_eq_left (hv v)]
  exact extend_complete g F (hedges e he) he edge ((mem_seen g F R vs es n u).mp h)

omit [Fintype E] in
private theorem fixed_complete (hv : ∀ v, v ∈ vs) (hedges : ∀ e ∈ F, e ∈ es)
    {n : ℕ} (hf : seen g F R vs es n = seen g F R vs es (n+1))
    {v w : V} (path : First.Reach g F v w) (hr : w ∈ R) : v ∈ seen g F R vs es n := by
  induction path with
  | refl v => exact seen_mono g F hv (Nat.zero_le n) (seen_root g F hv hr)
  | @step v u w e he edge _ ih =>
    rw [hf]
    exact seen_step g F hv hedges he edge (ih hr)

omit [Fintype E] in
/-- Breadth-first search is complete after at most the number of vertices
many materialized layers, without a prior bound on the Reach witness. -/
theorem routes_complete (hv : ∀ v, v ∈ vs) (hedges : ∀ e ∈ F, e ∈ es)
    {v w : V} (path : First.Reach g F v w) (hr : w ∈ R) :
    (lookup v (routes g F R vs es (Fintype.card V))).isSome := by
  rw [← mem_seen]
  by_contra hn
  let N := Fintype.card V
  have hstrict (i : ℕ) (hi : i < N) : seen g F R vs es i ⊂ seen g F R vs es (i+1) := by
    have hsub := seen_mono_next (R := R) (es := es) g F hv i
    refine ⟨hsub, fun h => ?_⟩
    have he := Subset.antisymm hsub h
    have hc := fixed_complete g F hv hedges he path hr
    exact hn (seen_mono g F hv hi.le hc)
  have hlarge (i : ℕ) (hi : i ≤ N) : i ≤ (seen g F R vs es i).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := card_lt_card (hstrict i (Nat.lt_of_succ_le hi))
      have hp := ih (Nat.le_of_succ_le hi)
      omega
  have hcard := hlarge N (Nat.le_refl _)
  have hsmall : seen g F R vs es N ⊂ (univ : Finset V) :=
    ⟨subset_univ _, fun h => hn (h (mem_univ v))⟩
  have h := card_lt_card hsmall
  rw [card_univ] at h
  exact Nat.not_lt_of_ge hcard h

end Finder

section ComputedCopies
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {g : Graph V E} {r : V} {c : E → ℚ} {β : V → ℚ}
    {K R T : Finset V} {B : Finset E}

/-- With a supplied rooted rescan and complete vertex/edge enumerations,
compute the parity copy set, using breadth-first paths whose existence and
length are proved above. No path oracle is required. -/
def copiesFromRescan (a : First.Trace g r c β K T B)
    (f : First.Rescan g a.fam K R B) (vs : List V) (es : List E)
    (hn : vs.Nodup) (hv : ∀ v, v ∈ vs) (he : ∀ e ∈ f.F, e ∈ es) : First.Copies a R := by
  let tab := routes g f.F R vs es (Fintype.card V)
  let get := fun v => (lookup v tab).getD (v,[])
  let term := vs.filter (· ∈ T)
  have ht : term.toFinset = T := by
    ext v
    simp [term,hv]
  refine copiesFromPaths a f term (fun v => (get v).2) (fun v => (get v).1)
    (hn.filter _) ht (fun v h => ?_)
  have hT : v ∈ T := by simpa [term,hv] using h
  obtain ⟨w,hw,path⟩ := f.reach v (a.terminals hT)
  have hs := routes_complete g f.F hv he path hw
  change (lookup v tab).isSome at hs
  cases hp : lookup v tab with
  | none => simp [hp] at hs
  | some p =>
    obtain ⟨w,walk⟩ := p
    obtain ⟨hr,hp',_⟩ := routes_sound g f.F _ _ _ _ hp
    simpa [get,hp] using And.intro hr hp'

end ComputedCopies

section AssembledSupplement
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {g : Graph V E} {r : V} {c x : E → ℚ} {β y : V → ℚ}
    {K T : Finset V} {B : Finset E}

/-- The selected copy set is computed by BFS and toggling for each
threshold. No rescan is needed for non-support thresholds. -/
def pickFromRescans (a : First.Trace g r c β K T B)
    (rs : ∀ t ∈ thresholdSet y, First.Rescan g a.fam K (First.marks K y t) B)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hv : ∀ v, v ∈ vs)
    (he : ∀ e, e ∈ es) (t : ℚ) : Finset E :=
  if h : t ∈ thresholdSet y then (copiesFromRescan a (rs t h) vs es hn hv (fun e _ => he e)).I
  else ∅

/-- Entire deterministic supplement, parametrized only by the supplied
rescans at each support threshold. -/
def supplementFromRescans (a : First.Trace g r c β K T B)
    (rs : ∀ t ∈ thresholdSet y, First.Rescan g a.fam K (First.marks K y t) B)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hv : ∀ v, v ∈ vs)
    (he : ∀ e, e ∈ es) : E → ℚ :=
  supplement y (pickFromRescans a rs vs es hn hv he)

theorem supplementFromRescans_spec (a : First.Trace g r c β K T B)
    (hx : ∀ e, 0 ≤ x e) (hy0 : ∀ v, 0 ≤ y v)
    (hy1 : ∀ v, y v ≤ 1) (hyr : y r = 1)
    (hcut : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ mass x (g.cut S))
    (rs : ∀ t ∈ thresholdSet y, First.Rescan g a.fam K (First.marks K y t) B)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hv : ∀ v, v ∈ vs)
    (he : ∀ e, e ∈ es) :
    let u := supplementFromRescans a rs vs es hn hv he
    (∀ e, 0 ≤ u e) ∧ (∀ e ∉ B, u e = 0) ∧
      (∀ S : Finset V, r ∉ S → oddCut T S →
        1 ≤ mass (fun e => x e / 2 + u e) (g.cut S)) ∧
      (∑ e ∈ B, c e) + cost c u ≤ cost c x +
        ∑ v, if v ∈ K then 4 * (1 - y v) * β v else -(2 * y v * β v) := by
  apply supplement_spec a hx hy0 hy1 hyr hcut _
  intro t ht
  exact ⟨copiesFromRescan a (rs t ht) vs es hn hv (fun e _ => he e),
    by simp [pickFromRescans,ht]⟩

end AssembledSupplement
section HistoryScan
open Scan
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {W R S X K A B Q : Finset V} {D F L H : Finset E}
    {fam ls rs : Finset (Finset V)} {a b head : E → V}

private theorem computed_enters_side (_l : Result g ls A R L a) (r : Result g rs B R H b)
    (d : Disjoint X B) (hl : ∀ e ∈ L, head e = a e)
    (hr : ∀ e ∈ H, head e = b e) {e : E}
    (he : Enters g (L ∪ H) head X e) : Enters g L a X e := by
  rcases mem_union.mp he.1 with h|h
  · exact ⟨h,he.2.1,hl e h ▸ he.2.2⟩
  · have hh : head e ∈ B := by
      rw [hr e h]
      rcases r.guard.ends e h with ha|hb
      · rw [ha]; exact (r.rooted.supp e h).1
      · rw [hb]; exact (r.rooted.supp e h).2
    exact (disjoint_left.mp d he.2.2 hh).elim

/-- Compose two scans on disjoint ground sets, using the original heads
on each side. The ground sets may exceed the currently surviving vertices. -/
theorem computed_pair {U T : Finset V} (l : Result g ls A R L a) (r : Result g rs B R H b)
    (d : Disjoint U T) (al : A ⊆ U) (br : B ⊆ T)
    (sl : ∀ S ∈ ls, S ⊆ U) (sr : ∀ S ∈ rs, S ⊆ T) :
    Result g (ls ∪ rs) (A ∪ B) R (L ∪ H) (fun e => if e ∈ L then a e else b e) := by
  let head := fun e => if e ∈ L then a e else b e
  change Result g (ls ∪ rs) (A ∪ B) R (L ∪ H) head
  have hl (e) (he : e ∈ L) : head e = a e := ite_eq_left he
  have hr (e) (he : e ∈ H) : head e = b e := by
    apply ite_eq_right
    intro he'
    exact disjoint_left.mp d (al (l.rooted.supp e he').1) (br (r.rooted.supp e he).1)
  have left (S) (hs : S ∈ ls) (e) (he : Enters g (L ∪ H) head S e) : Enters g L a S e :=
    computed_enters_side l r (Disjoint.mono (sl S hs) br d) hl hr he
  have right (S) (hs : S ∈ rs) (e) (he : Enters g (L ∪ H) head S e) : Enters g H b S e := by
    rw [union_comm] at he
    exact computed_enters_side r l (Disjoint.mono (sr S hs) al d.symm) hr hl he
  refine ⟨⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro e he
    rcases mem_union.mp he with he|he
    · exact ⟨mem_union_left _ (l.rooted.supp e he).1,mem_union_left _ (l.rooted.supp e he).2⟩
    · exact ⟨mem_union_right _ (r.rooted.supp e he).1,mem_union_right _ (r.rooted.supp e he).2⟩
  · intro X dx v hv hx
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨e,he,hc⟩ := l.rooted.cut X dx v hv hx
      exact ⟨e,mem_union_left _ he,hc⟩
    · obtain ⟨e,he,hc⟩ := r.rooted.cut X dx v hv hx
      exact ⟨e,mem_union_right _ he,hc⟩
  · intro e he
    rcases mem_union.mp he with he|he
    · rw [hl _ he]; exact l.guard.ends e he
    · rw [hr _ he]; exact r.guard.ends e he
  · intro S hs e f he hf
    rcases mem_union.mp hs with hs|hs
    · exact l.guard.unique S hs e f (left S hs e he) (left S hs f hf)
    · exact r.guard.unique S hs e f (right S hs e he) (right S hs f hf)
  · intro S hs e he
    rcases mem_union.mp hs with hs|hs
    · exact l.guard.clear S hs e (left S hs e he)
    · exact r.guard.clear S hs e (right S hs e he)


/-- Replace a temporary mark x by an incoming arc from the marked side. -/
theorem computed_attach (p : Result g ls A (insert x R) L a) (q : Result g rs B R H b)
    (d : Disjoint A B) (unmarked : Disjoint A R)
    (sl : ∀ S ∈ ls, S ⊆ A) (sr : ∀ S ∈ rs, S ⊆ B)
    (e : E) (xa : x ∈ A) (yb : y ∈ B)
    (hxy : (g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y)) :
    Result g (insert (A ∪ B) (ls ∪ rs)) (A ∪ B) R (insert e (L ∪ H))
      (fun f => if f = e then x else if f ∈ L then a f else b f) := by
  have nx := disjoint_left.mp d xa
  have noq (S : Finset V) (hs : S ∈ rs) : x ∉ S := fun hi => nx (sr S hs hi)
  have q' : Result g rs B (insert x R) H b := by
    refine ⟨⟨q.rooted.supp,?_⟩, q.guard.marks_add _ noq⟩
    exact fun X dx => q.rooted.cut X (dx.mono_right (subset_insert _ _))
  let u := fun f => if f ∈ L then a f else b f
  have pu : Result g (ls ∪ rs) (A ∪ B) (insert x R) (L ∪ H) u :=
    computed_pair p q' d (Subset.refl _) (Subset.refl _) sl sr
  let head := fun f => if f = e then x else u f
  change Result g (insert (A ∪ B) (ls ∪ rs)) (A ∪ B) R (insert e (L ∪ H)) head
  have hx : head e = x := ite_eq_left rfl
  have supp : ∀ f ∈ insert e (L ∪ H), g.a f ∈ A ∪ B ∧ g.b f ∈ A ∪ B := by
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · rcases hxy with ⟨ha,hb⟩|⟨hb,ha⟩
      · rw [ha,hb]; exact ⟨mem_union_left _ xa, mem_union_right _ yb⟩
      · rw [ha,hb]; exact ⟨mem_union_right _ yb, mem_union_left _ xa⟩
    · exact pu.rooted.supp _ hf
  have old {S f} (hf : Enters g (insert e (L ∪ H)) head S f) (hn : f ≠ e) :
      Enters g (L ∪ H) u S f := by
    have hu : head f = u f := ite_eq_right hn
    exact ⟨(mem_insert.mp hf.1).resolve_left hn,hf.2.1,hu ▸ hf.2.2⟩
  have forced (S) (hs : S ∈ ls ∪ rs) (hi : x ∈ S)
      (f) (hf : Enters g (insert e (L ∪ H)) head S f) : f = e := by
    by_contra hn
    exact disjoint_left.mp (pu.guard.clear _ hs _ (old hf hn)) hi (mem_insert_self _ _)
  refine ⟨⟨supp,?_⟩,Guard.addTop ?_ supp⟩
  · intro X dx v hv hi
    by_cases hxi : x ∈ X
    · by_cases hyi : y ∈ X
      · obtain ⟨f,hf,hc⟩ := q.rooted.cut X dx y yb hyi
        exact ⟨f,mem_insert_of_mem (mem_union_right _ hf),hc⟩
      · refine ⟨e,mem_insert_self _ _,?_⟩
        rcases hxy with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [Graph.cut,ha,hb,hxi,hyi]
    · have dd : Disjoint X (insert x R) := by
        refine disjoint_left.mpr fun w hw hm => ?_
        rcases mem_insert.mp hm with rfl|hm
        · exact hxi hw
        · exact disjoint_left.mp dx hw hm
      obtain ⟨f,hf,hc⟩ := pu.rooted.cut _ dd v hv hi
      exact ⟨f,mem_insert_of_mem hf,hc⟩
  · constructor
    · intro f hf
      by_cases hn : f = e
      · subst f
        rw [hx]
        exact hxy.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
      · have hu : head f = u f := ite_eq_right hn
        rw [hu]
        exact pu.guard.ends _ ((mem_insert.mp hf).resolve_left hn)
    · intro S hs f j hf hj
      by_cases hi : x ∈ S
      · exact (forced _ hs hi _ hf).trans (forced _ hs hi _ hj).symm
      · have nf : f ≠ e := by
          intro hfe
          subst f
          exact hi (hx ▸ hf.2.2)
        have nj : j ≠ e := by
          intro hje
          subst j
          exact hi (hx ▸ hj.2.2)
        exact pu.guard.unique _ hs _ _ (old hf nf) (old hj nj)
    · intro S hs f hf
      by_cases hn : f = e
      · subst f
        have hi : x ∈ S := hx ▸ hf.2.2
        rcases mem_union.mp hs with hl|hr
        · exact unmarked.mono_left (sl _ hl)
        · exact (noq S hr hi).elim
      · exact (pu.guard.clear _ hs _ (old hf hn)).mono_right (subset_insert _ _)


/-- The merger history retained as runtime data, rather than a proof of
its existence. The set indices match the earlier structural history. -/
inductive HistoryData (g : Graph V E) (Q : Finset V) :
    Finset V → Finset E → Finset (Finset V) → Type
  | start (W : Finset V) (h : W ⊆ Q ∨ W.card ≤ 1) : HistoryData g Q W ∅ {W}
  | merge {A B : Finset V} {DA DB : Finset E} {famA famB : Finset (Finset V)}
      (p : HistoryData g Q A DA famA) (q : HistoryData g Q B DB famB) (dis : Disjoint A B)
      (e : E) (cross : (g.a e ∈ A ∧ g.b e ∈ B) ∨ (g.b e ∈ A ∧ g.a e ∈ B)) :
      HistoryData g Q (A ∪ B) (insert e (DA ∪ DB)) (insert (A ∪ B) (famA ∪ famB))

omit [Fintype E] in
theorem HistoryData.history (p : HistoryData g Q W D fam) : History g Q W D fam := by
  induction p with
  | start W h => exact History.start W h
  | merge p q d e cross ih jh => exact History.merge ih jh d e cross

/-- Runtime scan output with its proof of the guard and root invariants. -/
structure ScanOutput (g : Graph V E) (fam : Finset (Finset V)) (W R : Finset V) (D : Finset E) where
  edges : Finset E
  head : E → V
  sub : edges ⊆ D
  result : Result g fam W R edges head

def attachOutput {DA DB : Finset E} {x y : V}
    (l : ScanOutput g ls A (insert x R) DA) (r : ScanOutput g rs B R DB)
    (sl : ∀ S ∈ ls, S ⊆ A) (sr : ∀ S ∈ rs, S ⊆ B)
    (d : Disjoint A B) (e : E) (hx : x ∈ A) (hy : y ∈ B)
    (he : (g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y))
    (ha : Disjoint A R) : ScanOutput g (insert (A ∪ B) (ls ∪ rs)) (A ∪ B) R (insert e (DA ∪ DB)) :=
  ⟨insert e (l.edges ∪ r.edges),
    fun f => if f = e then x else if f ∈ l.edges then l.head f else r.head f,
    insert_subset_insert _ (union_subset_union l.sub r.sub),
    computed_attach l.result r.result d ha sl sr e hx hy he⟩

/-- Recursive multi-root merger scan. Each merger has exactly one
recursive call for each child, with an additional temporary root on a
child lacking a root. Both marked children omit the joining edge. -/
def HistoryData.scan {W : Finset V} {D : Finset E} {fam : Finset (Finset V)} (p : HistoryData g Q W D fam) (R : Finset V)
    (hQ : Q ⊆ R) (hit : ¬ Disjoint W R) : ScanOutput g fam W R D :=
  match p with
  | .start W h => by
    have hr : W ⊆ R := by
      rcases h with h|h
      · exact Subset.trans h hQ
      · obtain ⟨x,hx,hxr⟩ := not_disjoint_iff.mp hit
        intro y hy
        rw [card_le_one.mp h y hy x hx]
        exact hxr
    refine ⟨∅, g.a, Subset.refl _,⟨⟨by simp,?_⟩,⟨by simp,?_,?_⟩⟩⟩
    · exact fun _ dx _ hv hx => False.elim (disjoint_left.mp dx hx (hr hv))
    · intro S hs e f he; simp [Enters] at he
    · intro S hs e he; simp [Enters] at he
  | @HistoryData.merge _ _ _ _ _ _ A B DA DB ls rs p q d e cross => by
    let x := if g.a e ∈ A then g.a e else g.b e
    let y := if g.a e ∈ A then g.b e else g.a e
    have hxy : x ∈ A ∧ y ∈ B ∧
        ((g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y)) := by
      by_cases h : g.a e ∈ A
      · rcases cross with ⟨ha,hb⟩|⟨hb,ha⟩
        · simp [x,y,h,hb]
        · exact (disjoint_left.mp d h ha).elim
      · rcases cross with ⟨ha,hb⟩|⟨hb,ha⟩
        · exact (h ha).elim
        · simp [x,y,h,hb,ha]
    if ha : Disjoint A R then
      have hb : ¬ Disjoint B R := fun h => hit (disjoint_union_left.mpr ⟨ha,h⟩)
      exact attachOutput (p.scan (insert x R) (Subset.trans hQ (subset_insert _ _))
        (fun hh => disjoint_left.mp hh hxy.1 (mem_insert_self _ _)))
        (q.scan R hQ hb) p.history.sub q.history.sub d e hxy.1 hxy.2.1 hxy.2.2 ha
    else if hb : Disjoint B R then
      rw [union_comm A B, union_comm ls rs, union_comm DA DB]
      exact attachOutput (q.scan (insert y R) (Subset.trans hQ (subset_insert _ _))
        (fun hh => disjoint_left.mp hh hxy.2.1 (mem_insert_self _ _)))
        (p.scan R hQ ha) q.history.sub p.history.sub d.symm e hxy.2.1 hxy.1
        (hxy.2.2.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)) hb
    else
      let l := p.scan R hQ ha
      let r := q.scan R hQ hb
      have h := computed_pair l.result r.result d (Subset.refl _) (Subset.refl _)
        p.history.sub q.history.sub
      exact ⟨l.edges ∪ r.edges, fun f => if f ∈ l.edges then l.head f else r.head f,
        Subset.trans (union_subset_union l.sub r.sub) (subset_insert _ _),
        ⟨h.rooted,h.guard.addTop h.rooted.supp⟩⟩

/-- The scan restricted to surviving edges is computed simply by
intersection. The pruning restriction theorem supplies connectivity
of a contained rooted subforest; hence the entire intersection is rooted. -/
def rescanFromHistory {r : V} {B : Finset E} {frozen : Finset V → Prop}
    (h : HistoryData g {r} W D fam) (p : Pruned g W {r} D frozen K B)
    (R : Finset V) (hrk : R ⊆ K) (hr : r ∈ R) : First.Rescan g fam K R B := by
  have hq : ({r} : Finset V) ⊆ R := singleton_subset_iff.mpr hr
  have hit : ¬ Disjoint W R := fun hd => disjoint_left.mp hd
    (p.sub (p.marks (mem_singleton_self _))) hr
  let out := h.scan R hq hit
  let F := out.edges ∩ B
  have root : Rooted g K R F := by
    obtain ⟨L, hl, hb, root⟩ := p.restr R hrk hq out.edges out.sub out.result.rooted
    have hlF : L ⊆ F := fun _ he => mem_inter.mpr ⟨hl he,hb he⟩
    refine ⟨fun e he => p.rooted.supp e (mem_inter.mp he).2,?_⟩
    intro S hd v hv hvS
    obtain ⟨e,he,hc⟩ := root.cut S hd v hv hvS
    exact ⟨e,hlF he,hc⟩
  have guard : Guard g fam R F out.head := out.result.guard.sub inter_subset_left
  exact ⟨F,out.head,inter_subset_right,guard.ends,root.reach,guard.one,
    fun S hs hd => guard.zero S hs (fun j => hd j.symm)⟩

end HistoryScan

section HistorySupplement
open Scan
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {g : Graph V E} {r : V} {c x : E → ℚ} {β y : V → ℚ}
    {W K T : Finset V} {D B : Finset E} {frozen : Finset V → Prop}

/-- The full supplement from a retained merger history and a pruning
certificate. This is equivalent to the supplied-rescan interface but
computes each rescan internally. -/
def supplementFromHistory (a : First.Trace g r c β K T B)
    (h : HistoryData g {r} W D a.fam) (p : Pruned g W {r} D frozen K B)
    (hyr : y r = 1) (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ v, y v ≤ 1)
    (vs : List V) (es : List E) (hn : vs.Nodup) (hv : ∀ v, v ∈ vs)
    (he : ∀ e, e ∈ es) : E → ℚ :=
  supplementFromRescans a (fun t ht => rescanFromHistory h p (First.marks K y t)
    (filter_subset _ _) (mem_filter.mpr ⟨a.root,by rw [hyr]; exact (thresholds_spec y hy0 hy1).1 t ht⟩))
    vs es hn hv he

theorem supplementFromHistory_spec (a : First.Trace g r c β K T B)
    (h : HistoryData g {r} W D a.fam) (p : Pruned g W {r} D frozen K B)
    (hx : ∀ e, 0 ≤ x e) (hy0 : ∀ v, 0 ≤ y v)
    (hy1 : ∀ v, y v ≤ 1) (hyr : y r = 1)
    (hcut : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ mass x (g.cut S))
    (vs : List V) (es : List E) (hn : vs.Nodup) (hv : ∀ v, v ∈ vs)
    (he : ∀ e, e ∈ es) :
    let u := supplementFromHistory a h p hyr hy0 hy1 vs es hn hv he
    (∀ e, 0 ≤ u e) ∧ (∀ e ∉ B, u e = 0) ∧
      (∀ S : Finset V, r ∉ S → oddCut T S →
        1 ≤ mass (fun e => x e / 2 + u e) (g.cut S)) ∧
      (∑ e ∈ B, c e) + cost c u ≤ cost c x +
        ∑ v, if v ∈ K then 4 * (1 - y v) * β v else -(2 * y v * β v) := by
  exact supplementFromRescans_spec a hx hy0 hy1 hyr hcut _ vs es hn hv he

end HistorySupplement

end PCTSP.ExecutableSupplementV7
