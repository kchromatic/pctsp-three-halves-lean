module

public import PCTSP.Basic

@[expose] public section

/-!
# Separating a passage at a contracted vertex (Section 5.1)

An edge is a label, so that parallel edges survive contraction. The proof
does not require a separate theorem on decomposing a graph into trails.
Instead, extend a partial trail using an unused edge of the symmetric
difference. At every vertex with equally many edges of either colour,
we keep the two used counts within one of each other. When the trail
closes this forces equality, since the total used degree is then even.
Removing its contribution leaves a pair of graphs to which the same
argument can be applied again.
-/

namespace PCTSP.Exchange
open Finset
variable {E V : Type} [DecidableEq E] [DecidableEq V]

/-- Number of incident edge labels. All used edges will have distinct ends. -/
def deg (a b : E → V) (J : Finset E) (v : V) : ℕ :=
  (J.filter fun e => a e = v ∨ b e = v).card

variable {a b : E → V} {R B X Y : Finset E} {w v : V}

omit [DecidableEq E] in
private theorem deg_mono (h : X ⊆ R) (u : V) : deg a b X u ≤ deg a b R u :=
  card_le_card (filter_subset_filter _ h)

private theorem add_edge (hsub : X ⊆ R) (hmore : deg a b X v < deg a b R v)
    (hne : ∀ e ∈ R, a e ≠ b e) :
    ∃ (X' : Finset E) (z : V), X' ⊆ R ∧ X'.card = X.card + 1 ∧ v ≠ z ∧
      ∀ u, deg a b X' u = deg a b X u + (if u = v ∨ u = z then 1 else 0) := by
  let p := fun e => a e = v ∨ b e = v
  have hn : ¬R.filter p ⊆ X.filter p := fun h => (Nat.not_le_of_lt hmore) (card_le_card h)
  obtain ⟨e, he, hx⟩ := Finset.not_subset.mp hn
  obtain ⟨heR, hev⟩ := mem_filter.mp he
  have heX : e ∉ X := fun h => hx (mem_filter.mpr ⟨h,hev⟩)
  have heq : ∃ z, v ≠ z ∧ ∀ u, (a e = u ∨ b e = u) ↔ (u = v ∨ u = z) := by
    rcases (show a e = v ∨ b e = v from hev) with hh|hh
    · refine ⟨b e, hh ▸ hne e heR, ?_⟩
      intro u
      rw [hh]
      exact or_congr eq_comm eq_comm
    · refine ⟨a e, hh ▸ (hne e heR).symm, ?_⟩
      intro u
      rw [hh]
      exact or_comm.trans (or_congr eq_comm eq_comm)
  obtain ⟨z,hz,hends⟩ := heq
  refine ⟨insert e X, z, ?_, card_insert_of_notMem heX, hz, ?_⟩
  · exact insert_subset heR hsub
  · intro u
    unfold deg
    rw [filter_insert]
    by_cases h : u = v ∨ u = z
    · rw [ite_eq_left ((hends u).mpr h), ite_eq_left h, card_insert_of_notMem]
      exact fun ha => heX (mem_filter.mp ha).1
    · rw [ite_eq_right (mt (hends u).mp h), ite_eq_right h, Nat.add_zero]

/-- The used edges are X and Y. Vertex w is the beginning, v the
current end. Discrepancy is constrained only at colour-balanced vertices. -/
private structure Trace (a b : E → V) (R B X Y : Finset E) (w v : V) : Prop where
  left : X ⊆ R
  right : Y ⊆ B
  start : deg a b X w + deg a b Y w = if v = w then 2 else 1
  parity : ∀ u, u ≠ w → (deg a b X u + deg a b Y u) % 2 = if u = v then 1 else 0
  balance : ∀ u, u ≠ w → deg a b R u = deg a b B u →
    deg a b X u ≤ deg a b Y u + 1 ∧ deg a b Y u ≤ deg a b X u + 1

omit [DecidableEq E] in
private theorem flip (tr : Trace a b R B X Y w v) : Trace a b B R Y X w v where
  left := tr.right
  right := tr.left
  start := by rw [Nat.add_comm]; exact tr.start
  parity := fun u h => by rw [Nat.add_comm]; exact tr.parity u h
  balance := fun u h hbal => (tr.balance u h hbal.symm).symm

private theorem start (hmore : 2 ≤ deg a b R w) (hne : ∀ e ∈ R, a e ≠ b e) (B : Finset E) :
    ∃ X Y z, Trace a b R B X Y w z := by
  have empty (u : V) : deg a b ∅ u = 0 := by simp [deg]
  obtain ⟨X,z,hl,_,hz,hX⟩ := add_edge (empty_subset R)
    (show deg a b ∅ w < deg a b R w by rw [empty]; omega) hne
  refine ⟨X,∅,z,hl,empty_subset _,?_,?_,?_⟩
  · simp [hX, empty, hz.symm]
  · intro u hu
    by_cases h : u = z <;> simp [hX, empty, hu, h]
  · intro u hu _
    by_cases h : u = z <;> simp [hX, empty, hu, h]

private theorem move (tr : Trace a b R B X Y w v) (ne : v ≠ w)
    (hmore : deg a b X v < deg a b R v)
    (pick : deg a b R v = deg a b B v → deg a b X v < deg a b Y v)
    (hne : ∀ e ∈ R, a e ≠ b e) :
    ∃ X' z, Trace a b R B X' Y w z ∧ X'.card = X.card + 1 := by
  obtain ⟨X',z,hl,hcard,hz,hX⟩ := add_edge tr.left hmore hne
  refine ⟨X',z,⟨hl,tr.right,?_,?_,?_⟩,hcard⟩
  · have hs := tr.start
    rw [ite_eq_right ne] at hs
    rw [hX]
    by_cases h : z = w <;> simp [ne.symm, h, Ne.symm] <;> omega
  · intro u hu
    have h := tr.parity u hu
    rw [hX]
    by_cases huv : u = v
    · subst u
      simp [hz] at h ⊢
      omega
    · rw [ite_eq_right huv] at h
      by_cases huz : u = z
      · rw [ite_eq_left (Or.inr huz), ite_eq_left huz]
        omega
      · rw [ite_eq_right (not_or.mpr ⟨huv,huz⟩), ite_eq_right huz]
        omega
  · intro u hu hbal
    obtain ⟨hl',hr'⟩ := tr.balance u hu hbal
    rw [hX]
    by_cases huv : u = v
    · subst u
      have h := pick hbal
      simp
      omega
    · have h := tr.parity u hu
      rw [ite_eq_right huv] at h
      split_ifs <;> omega

/-- Odd parity of the endpoint prevents getting stuck; in case the full
degrees agree, take a label of the colour used less often. -/
private theorem extend (tr : Trace a b R B X Y w v) (ne : v ≠ w)
    (par : ∀ u, deg a b R u % 2 = deg a b B u % 2)
    (hr : ∀ e ∈ R, a e ≠ b e) (hb : ∀ e ∈ B, a e ≠ b e) :
    ∃ X' Y' z, Trace a b R B X' Y' w z ∧ X.card + Y.card < X'.card + Y'.card := by
  have hp := tr.parity v ne
  rw [ite_eq_left rfl] at hp
  have hp' := par v
  have hx := deg_mono (a := a) (b := b) tr.left v
  have hy := deg_mono (a := a) (b := b) tr.right v
  have pick : (deg a b X v < deg a b R v ∧
        (deg a b R v = deg a b B v → deg a b X v < deg a b Y v)) ∨
      (deg a b Y v < deg a b B v ∧
        (deg a b B v = deg a b R v → deg a b Y v < deg a b X v)) := by omega
  rcases pick with ⟨hl,hh⟩|⟨hl,hh⟩
  · obtain ⟨X',z,tr',hc⟩ := move tr ne hl hh hr
    exact ⟨X',Y,z,tr',by omega⟩
  · obtain ⟨Y',z,tr',hc⟩ := move (flip tr) ne hl hh hb
    exact ⟨X,Y',z,flip tr',by omega⟩

private theorem close (par : ∀ u, deg a b R u % 2 = deg a b B u % 2)
    (hr : ∀ e ∈ R, a e ≠ b e) (hb : ∀ e ∈ B, a e ≠ b e)
    (tr : Trace a b R B X Y w v)
    (n : ℕ) (bound : R.card + B.card ≤ X.card + Y.card + n) :
    ∃ X' Y', Trace a b R B X' Y' w w := by
  induction n generalizing X Y v with
  | zero =>
    by_cases h : v = w
    · subst v
      exact ⟨X,Y,tr⟩
    obtain ⟨X',Y',_,tr',hl⟩ := extend tr h par hr hb
    have hx := card_le_card tr'.left
    have hy := card_le_card tr'.right
    omega
  | succ n ih =>
    by_cases h : v = w
    · subst v
      exact ⟨X,Y,tr⟩
    obtain ⟨X',Y',_,tr',hl⟩ := extend tr h par hr hb
    exact ih tr' (by omega)

private theorem deg_union (h : Disjoint X Y) (u : V) :
    deg a b (X ∪ Y) u = deg a b X u + deg a b Y u := by
  unfold deg
  rw [filter_union, card_union_of_disjoint]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) h

private theorem deg_sdiff (X Y : Finset E) (u : V) :
    deg a b (X \ Y) u + deg a b Y u = deg a b (X ∪ Y) u := by
  rw [← deg_union sdiff_disjoint, sdiff_union_self_eq_union]


private theorem deg_switch (hx : X ⊆ R \ B) (hy : Y ⊆ B \ R) (u : V) :
    deg a b ((B \ Y) ∪ X) u + deg a b Y u = deg a b B u + deg a b X u := by
  have hd : Disjoint (B \ Y) X :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hx h')).2 (mem_sdiff.mp h).1
  have hyB : Y ⊆ B := fun _ h => (mem_sdiff.mp (hy h)).1
  have hs := deg_sdiff (a := a) (b := b) B Y u
  rw [union_eq_left.mpr hyB] at hs
  rw [deg_union hd]
  omega

private theorem conserve (hx : X ⊆ R \ B) (hy : Y ⊆ B \ R) (e : E) :
    (if e ∈ (B \ Y) ∪ X then 1 else 0 : ℕ) + (if e ∈ (R \ X) ∪ Y then 1 else 0) =
      (if e ∈ R then 1 else 0) + (if e ∈ B then 1 else 0) := by
  by_cases ex : e ∈ X
  · obtain ⟨er,eb⟩ := mem_sdiff.mp (hx ex)
    have ey : e ∉ Y := fun h => eb (mem_sdiff.mp (hy h)).1
    simp [ex,ey,er,eb]
  by_cases ey : e ∈ Y
  · obtain ⟨eb,er⟩ := mem_sdiff.mp (hy ey)
    simp [ex,ey,er,eb]
  simp [ex,ey,add_comm]

/-- Exchange one passage at w between a join j and a join j0 that avoids w.
Both output joins obey every degree-at-most-two constraint obeyed by both
inputs, and all labelled edges are conserved with multiplicities. -/
theorem separate (j j0 : Finset E) (hne : ∀ e ∈ j ∪ j0, a e ≠ b e) (w : V)
    (hz : deg a b j0 w = 0) (hp : 2 ≤ deg a b j w)
    (parity : ∀ v, deg a b j v % 2 = deg a b j0 v % 2) :
    ∃ x y : Finset E, deg a b x w = 2 ∧ deg a b y w + 2 = deg a b j w ∧
      (∀ v, deg a b x v % 2 = deg a b j v % 2 ∧ deg a b y v % 2 = deg a b j v % 2) ∧
      (∀ v, deg a b j v ≤ 2 → deg a b j0 v ≤ 2 → deg a b x v ≤ 2 ∧ deg a b y v ≤ 2) ∧
      (∀ e, (if e ∈ x then 1 else 0 : ℕ) + (if e ∈ y then 1 else 0) =
        (if e ∈ j then 1 else 0) + (if e ∈ j0 then 1 else 0)) := by
  let R := j \ j0
  let B := j0 \ j
  have hr : ∀ e ∈ R, a e ≠ b e :=
    fun e h => hne e (mem_union_left _ (mem_sdiff.mp h).1)
  have hb : ∀ e ∈ B, a e ≠ b e :=
    fun e h => hne e (mem_union_right _ (mem_sdiff.mp h).1)
  have diff (u : V) : deg a b R u + deg a b j0 u = deg a b B u + deg a b j u := by
    unfold R B
    rw [deg_sdiff, deg_sdiff, union_comm j j0]
  have par (u : V) : deg a b R u % 2 = deg a b B u % 2 := by
    have := parity u
    have := diff u
    omega
  have hmore : 2 ≤ deg a b R w := by have := diff w; omega
  obtain ⟨X₀,Y₀,v,tr₀⟩ := start hmore hr B
  obtain ⟨X,Y,tr⟩ := close par hr hb tr₀ (R.card+B.card) (by omega)
  let x := (j0 \ Y) ∪ X
  let y := (j \ X) ∪ Y
  have dx (u : V) : deg a b x u + deg a b Y u = deg a b j0 u + deg a b X u :=
    deg_switch tr.left tr.right u
  have dy (u : V) : deg a b y u + deg a b X u = deg a b j u + deg a b Y u :=
    deg_switch tr.right tr.left u
  have hy : deg a b Y w ≤ deg a b j0 w :=
    deg_mono (tr.right.trans sdiff_subset) w
  have hs := tr.start
  rw [ite_eq_left rfl] at hs
  have heven (u : V) : (deg a b X u + deg a b Y u) % 2 = 0 := by
    by_cases h : u = w
    · subst u
      rw [hs]
    · rw [tr.parity u h, ite_eq_right h]
  refine ⟨x,y,?_,?_,?_,?_,conserve tr.left tr.right⟩
  · have := dx w
    omega
  · have := dy w
    omega
  · intro u
    have := dx u
    have := dy u
    have := heven u
    have := parity u
    omega
  · intro u hu hu0
    have := dx u
    have := dy u
    have := parity u
    by_cases he : deg a b j u = deg a b j0 u
    · have hne' : u ≠ w := by intro h; subst u; omega
      have hbal : deg a b R u = deg a b B u := by have := diff u; omega
      obtain ⟨hl,hr'⟩ := tr.balance u hne' hbal
      have := heven u
      omega
    · omega

/-- Conservation of labelled edges is simultaneous conservation of
every additive cost, including the modified costs used in pricing. -/
theorem total_exchange [Fintype E] {j j0 x y : Finset E} (weight : E → ℚ)
    (hc : ∀ e, (if e ∈ x then 1 else 0 : ℕ) + (if e ∈ y then 1 else 0) =
      (if e ∈ j then 1 else 0) + (if e ∈ j0 then 1 else 0)) :
    (∑ e ∈ x, weight e) + (∑ e ∈ y, weight e) =
      (∑ e ∈ j, weight e) + (∑ e ∈ j0, weight e) := by
  have tot (s : Finset E) :
      (∑ e ∈ s, weight e) = ∑ e, if e ∈ s then weight e else 0 := by
    rw [← sum_filter]
    simp
  rw [tot x, tot y, tot j, tot j0, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have h := congrArg (fun n : ℕ => n • weight e) (hc e)
  simpa [add_smul,ite_smul] using h

end PCTSP.Exchange

