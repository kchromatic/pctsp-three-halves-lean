module

public import PCTSP.Model

@[expose] public section

/-!
# Section 8.1: prize subdivision

There are n interior sites and n+1 links. Site i ∈ range n is at
position i+1. Link i ∈ range (n+1) runs from position i to i+1.
We reason about integral traversal counts. The minimum count along
a chain can be used as its through multiplicity. A zero-count link
allows us to charge every visited internal site to a distinct link
used at least twice, by taking a cut between those two links.
-/

open Finset

namespace PCTSP.Edges

/-- Capacity crossing a binary coloring of one chain. -/
def along {R : Type} [AddCommMonoid R] (n : ℕ) (x : ℕ → R)
    (f : ℕ → Bool) : R :=
  ∑ i ∈ range (n+1), if f i = f (i+1) then 0 else x i

theorem along_nonneg {n : ℕ} {x : ℕ → ℚ} (h : ∀ i ≤ n, 0 ≤ x i)
    (f : ℕ → Bool) : 0 ≤ along n x f := by
  apply sum_nonneg
  intro i hi
  split
  · exact le_rfl
  · exact h i (Nat.le_of_lt_succ (mem_range.mp hi))

/-- If the ends of a subpath have different colors, it contains a crossing. -/
private theorem cross_between (f : ℕ → Bool) {u v : ℕ}
    (huv : u ≤ v) (hd : f u ≠ f v) :
    ∃ i, u ≤ i ∧ i < v ∧ f i ≠ f (i+1) := by
  induction v, huv using Nat.le_induction with
  | base => exact False.elim (hd rfl)
  | succ v h ih =>
    by_cases h' : f v = f (v+1)
    · obtain ⟨i,hi,hi',he⟩ := ih (fun h'' => hd (h''.trans h'))
      exact ⟨i,hi,Nat.lt_succ_of_lt hi',he⟩
    · exact ⟨v,h,Nat.lt_succ_self _,h'⟩

theorem cross_once {n : ℕ} {c : ℚ} (hc : 0 ≤ c) {f : ℕ → Bool}
    (hd : f 0 ≠ f (n+1)) :
    c ≤ along n (fun _ => c) f := by
  obtain ⟨i,_,hi,he⟩ := cross_between f (Nat.zero_le _) hd
  let g : ℕ → ℚ := fun j => if f j = f (j+1) then 0 else c
  have hn : ∀ j ∈ range (n+1), 0 ≤ g j := by
    intro j _
    dsimp [g]
    split <;> first | exact hc | exact le_rfl
  calc c = g i := (ite_eq_right he).symm
       _ ≤ ∑ j ∈ range (n+1), g j := single_le_sum hn (mem_range.mpr hi)

theorem cross_twice {n t : ℕ} {c : ℚ} (hc : 0 ≤ c) {f : ℕ → Bool}
    (ht : t ≤ n+1) (ha : f 0 ≠ f t) (hb : f t ≠ f (n+1)) :
    2*c ≤ along n (fun _ => c) f := by
  obtain ⟨i,_,hi,he⟩ := cross_between f (Nat.zero_le _) ha
  obtain ⟨j,hj,hj',he'⟩ := cross_between f ht hb
  have hij : i ≠ j := by omega
  let g : ℕ → ℚ := fun k => if f k = f (k+1) then 0 else c
  have hs : ({i,j} : Finset ℕ) ⊆ range (n+1) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    exact mem_range.mpr (by omega)
  calc 2*c = ∑ k ∈ ({i,j} : Finset ℕ), g k := by
                simp [g, hij, he, he', two_mul]
       _ ≤ ∑ k ∈ range (n+1), g k := by
          apply sum_le_sum_of_subset_of_nonneg hs
          intro k _ _
          dsimp [g]
          split <;> first | exact hc | exact le_rfl

/-- Cross exactly at link j if the endpoint colors differ. -/
def once (l r : Bool) (j i : ℕ) : Bool := if i ≤ j then l else r

theorem along_once {R : Type} [AddCommMonoid R] {n j : ℕ}
    (hj : j ≤ n) (x : ℕ → R) (l r : Bool) :
    along n x (once l r j) = if l = r then 0 else x j := by
  unfold along
  rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · simp [once]
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · simp [once, h.le, Nat.succ_le_of_lt h]
    · simp [once, not_le.mpr h, show ¬ i+1 ≤ j by omega]

/-- Color the interval between links i and j, in either order. -/
def strip (i j k : ℕ) : Bool :=
  if min i j < k ∧ k ≤ max i j then true else false

theorem along_strip {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j)
    (x : ℕ → ℕ) : along n x (strip i j) = x i + x j := by
  let F : ℕ → ℕ := fun k =>
    if strip i j k = strip i j (k+1) then 0 else x k
  have hs : ({i,j} : Finset ℕ) ⊆ range (n+1) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    exact mem_range.mpr (by omega)
  have he : ∀ k ∈ range (n+1), k ∉ ({i,j} : Finset ℕ) → F k = 0 := by
    intro k _ hk
    simp only [mem_insert, mem_singleton] at hk
    dsimp [F]
    apply ite_eq_left
    unfold strip
    split_ifs <;> first | rfl | omega
  calc along n x (strip i j) = ∑ k ∈ ({i,j} : Finset ℕ), F k :=
        (sum_subset hs he).symm
       _ = x i + x j := by
         have ha : F i = x i := by
           dsimp [F]
           apply ite_eq_right
           unfold strip
           split_ifs <;> first | decide | omega
         have hb : F j = x j := by
           dsimp [F]
           apply ite_eq_right
           unfold strip
           split_ifs <;> first | decide | omega
         rw [sum_pair hne,ha,hb]

/-- Link charged to site i in the presence of a missing link j. -/
def bill (j i : ℕ) := if i < j then i else i+1

theorem excursion_count {n j : ℕ} (hj : j ≤ n) (x : ℕ → ℕ) (hz : x j = 0)
    (I : Finset ℕ) (hI : I ⊆ range n)
    (hcut : ∀ f : ℕ → Bool, f 0 = false → f (n+1) = false →
      ∀ i ∈ I, f (i+1) = true → 2 ≤ along n x f) :
    2*I.card ≤ ∑ k ∈ range (n+1), x k := by
  have hb : ∀ i ∈ I, 2 ≤ x (bill j i) := by
    intro i hi
    have hl := mem_range.mp (hI hi)
    have hne : bill j i ≠ j := by unfold bill; split <;> omega
    have hle : bill j i ≤ n := by unfold bill; split <;> omega
    have h0 : strip (bill j i) j 0 = false := by simp [strip]
    have hn : strip (bill j i) j (n+1) = false := by
      unfold strip
      split <;> first | rfl | omega
    have hk : strip (bill j i) j (i+1) = true := by
      unfold strip
      apply ite_eq_left
      unfold bill
      split <;> constructor <;> omega
    have hh := hcut _ h0 hn i hi hk
    rwa [along_strip hle hj hne, hz, Nat.add_zero] at hh
  have hinj : Set.InjOn (bill j) (I : Set ℕ) := by
    intro i _ k _ h
    unfold bill at h
    split_ifs at h <;> omega
  have hs : I.image (bill j) ⊆ range (n+1) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have hl := mem_range.mp (hI hi)
    apply mem_range.mpr
    unfold bill
    split <;> omega
  calc 2*I.card = ∑ _i ∈ I, 2 := by simp [mul_comm]
       _ ≤ ∑ i ∈ I, x (bill j i) := sum_le_sum hb
       _ = ∑ k ∈ I.image (bill j), x k := (sum_image hinj).symm
       _ ≤ ∑ k ∈ range (n+1), x k :=
         sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)


/-! ## Original and subdivision cut conditions -/

variable {V E : Type} [DecidableEq V] [Fintype E] {g : Graph V E} {r : V}
  {n : ℕ}

def Ends (g : Graph V E) (n : ℕ) (S : Finset V) (f : E → ℕ → Bool) : Prop :=
  ∀ e, f e 0 = decide (g.a e ∈ S) ∧ f e (n+1) = decide (g.b e ∈ S)

def Cross {R : Type} [AddCommMonoid R] (n : ℕ) (x : E → ℕ → R)
    (f : E → ℕ → Bool) : R :=
  ∑ e, along n (x e) (f e)

structure MixedLP (g : Graph V E) (r : V) (x : E → ℚ) (y : V → ℚ)
    (q : E → ℚ) : Prop where
  x0 : ∀ e, 0 ≤ x e
  y0 : ∀ v, 0 ≤ y v
  y1 : ∀ v, y v ≤ 1
  root : y r = 1
  cover : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ mass x (g.cut S)
  q0 : ∀ e, 0 ≤ q e
  qx : ∀ e, q e ≤ x e
  qa : ∀ e, q e ≤ y (g.a e)
  qb : ∀ e, q e ≤ y (g.b e)

structure ChainLP (g : Graph V E) (r : V) (n : ℕ) (x : E → ℕ → ℚ)
    (y : V → ℚ) (q : E → ℕ → ℚ) : Prop where
  x0 : ∀ e i, i ≤ n → 0 ≤ x e i
  y0 : ∀ v, 0 ≤ y v
  y1 : ∀ v, y v ≤ 1
  root : y r = 1
  q0 : ∀ e i, i < n → 0 ≤ q e i
  q1 : ∀ e i, i < n → q e i ≤ 1
  cover : ∀ S : Finset V, r ∉ S → ∀ f, Ends g n S f →
    ∀ v ∈ S, 2 * y v ≤ Cross n x f
  internal : ∀ S : Finset V, r ∉ S → ∀ f, Ends g n S f →
    ∀ e i, i < n → f e (i+1) = true → 2 * q e i ≤ Cross n x f

variable {x : E → ℚ} {y : V → ℚ} {q : E → ℚ}

theorem lift_capacity (hx : ∀ e, 0 ≤ x e) {S : Finset V} {f : E → ℕ → Bool}
    (hf : Ends g n S f) :
    mass x (g.cut S) ≤ Cross n (fun e _ => x e) f := by
  unfold mass Graph.cut Cross
  rw [sum_filter]
  apply sum_le_sum
  intro e _
  split
  · next h =>
      apply cross_once (hx e)
      rw [(hf e).1, (hf e).2]
      rcases h with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [ha,hb]
  · exact along_nonneg (fun _ _ => hx e) _

theorem liftLP (h : MixedLP g r x y q) (n : ℕ) :
    ChainLP g r n (fun e _ => x e) y (fun e _ => q e) := by
  refine ⟨fun e _ _ => h.x0 e, h.y0, h.y1, h.root, fun e _ _ => h.q0 e,
    fun e _ _ => (h.qa e).trans (h.y1 _), ?_, ?_⟩
  · intro S hr f hf v hv
    exact (h.cover S hr v hv).trans (lift_capacity h.x0 hf)
  intro S hr f hf e i hi hfi
  by_cases ha : g.a e ∈ S
  · exact (mul_le_mul_of_nonneg_left (h.qa e) (by norm_num : (0:ℚ) ≤ 2)).trans
      ((h.cover S hr _ ha).trans (lift_capacity h.x0 hf))
  by_cases hb : g.b e ∈ S
  · exact (mul_le_mul_of_nonneg_left (h.qb e) (by norm_num : (0:ℚ) ≤ 2)).trans
      ((h.cover S hr _ hb).trans (lift_capacity h.x0 hf))
  have hk : 2 * x e ≤ along n (fun _ => x e) (f e) := by
    apply cross_twice (t := i+1) (h.x0 e) (by omega)
    · simp [(hf e).1,ha,hfi]
    · simp [(hf e).2,hb,hfi]
  apply le_trans ((mul_le_mul_of_nonneg_left (h.qx e)
    (by norm_num : (0:ℚ) ≤ 2)).trans hk)
  exact single_le_sum (f := fun d => along n (fun _ => x d) (f d))
    (fun d _ => along_nonneg (fun _ _ => h.x0 d) _) (mem_univ e)

variable [Fintype V]

def mixedValue (c p : E → ℚ) (π : V → ℚ) (x : E → ℚ) (y : V → ℚ)
    (q : E → ℚ) : ℚ :=
  cost c x + (∑ e, (1 - q e) * p e) + ∑ v, (1 - y v) * π v

def chainValue (n : ℕ) (c p : E → ℚ) (π : V → ℚ) (x : E → ℕ → ℚ)
    (y : V → ℚ) (q : E → ℕ → ℚ) : ℚ :=
  (∑ e, ∑ i ∈ range (n+1), (c e / (n+1)) * x e i) +
  (∑ e, ∑ i ∈ range n, (1 - q e i) * (p e / n)) + ∑ v, (1 - y v) * π v

omit [DecidableEq V] in
theorem lift_value (hn : 0 < n) (c p : E → ℚ) (π : V → ℚ) :
    chainValue n c p π (fun e _ => x e) y (fun e _ => q e) =
      mixedValue c p π x y q := by
  unfold chainValue mixedValue cost
  congr 2
  · apply sum_congr rfl
    intro e _
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  · apply sum_congr rfl
    intro e _
    rw [sum_const,card_range,nsmul_eq_mul]
    field_simp


/-! ## The actual subdivision graph and the lifted point -/

open Model

local instance prodType {A B : Type} [Fintype A] [Fintype B] :
    Fintype (A × B) := ⟨univ ×ˢ univ, fun _ => mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩

local instance sumType {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] : Fintype (A ⊕ B) :=
  ⟨(univ.image Sum.inl) ∪ (univ.image Sum.inr), by
    intro x; cases x <;> simp⟩

private theorem sum_pair_fin {A R : Type} [Fintype A] [AddCommMonoid R]
    (k : ℕ) (u : A × Fin k → R) (v : A → ℕ → R)
    (h : ∀ a i, u (a,i) = v a i.val) :
    ∑ d, u d = ∑ a, ∑ i ∈ range k, v a i := by
  rw [show (univ : Finset (A × Fin k)) = univ ×ˢ univ from rfl, sum_product]
  apply sum_congr rfl
  intro a _
  apply sum_bij (fun i _ => i.val)
  · exact fun i _ => mem_range.mpr i.isLt
  · exact fun _ _ _ _ he => Fin.ext he
  · exact fun i hi => ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩
  · exact fun i _ => h a i

private theorem sum_split {A B R : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [AddCommMonoid R] (u : A ⊕ B → R) :
    ∑ d, u d = (∑ a, u (Sum.inl a)) + ∑ b, u (Sum.inr b) := by
  have hd : Disjoint ((univ : Finset A).image (Sum.inl : A → A ⊕ B))
      (univ.image Sum.inr) := by
    rw [disjoint_left]
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    simp
  rw [show (univ : Finset (A ⊕ B)) = univ.image Sum.inl ∪ univ.image Sum.inr
    from rfl, sum_union hd, sum_image, sum_image]
  · exact fun _ _ _ _ h => Sum.inr.inj h
  · exact fun _ _ _ _ h => Sum.inl.inj h

abbrev Nodes (V E : Type) (n : ℕ) := V ⊕ (E × Fin n)
abbrev Links (E : Type) (n : ℕ) := E × Fin (n+1)

def site (g : Graph V E) (n : ℕ) (e : E) : ℕ → Nodes V E n
  | 0 => Sum.inl (g.a e)
  | i+1 => if h : i < n then Sum.inr (e,⟨i,h⟩) else Sum.inl (g.b e)

def subdivide (g : Graph V E) (n : ℕ) : Graph (Nodes V E n) (Links E n) where
  a t := site g n t.1 t.2.val
  b t := site g n t.1 (t.2.val+1)

def splitCost (n : ℕ) (c : E → ℚ) (t : Links E n) := c t.1 / (n+1 : ℚ)

def splitPenalty (n : ℕ) (p : E → ℚ) (π : V → ℚ) : Nodes V E n → ℚ
  | Sum.inl v => π v
  | Sum.inr t => p t.1 / n

def height (n : ℕ) (q : E → ℚ) (y : V → ℚ) : Nodes V E n → ℚ
  | Sum.inl v => y v
  | Sum.inr t => q t.1

variable [DecidableEq E]

omit [Fintype V] in
theorem subdivision_cut {R : Type} [AddCommMonoid R] (S : Finset (Nodes V E n))
    (z : Links E n → R) (Z : E → ℕ → R)
    (hz : ∀ e i, z (e,i) = Z e i.val)
    (f : E → ℕ → Bool)
    (hf : ∀ e i, i ≤ n+1 → f e i = decide (site g n e i ∈ S)) :
    ∑ t ∈ (subdivide g n).cut S, z t = Cross n Z f := by
  unfold Cross along Graph.cut
  rw [sum_filter]
  apply sum_pair_fin
  intro e i
  rw [hf _ _ (by omega), hf _ _ (by omega)]
  simp only [subdivide, hz]
  by_cases ha : site g n e i.val ∈ S <;>
    by_cases hb : site g n e (i.val+1) ∈ S <;> simp [ha,hb]

def originals (U : Finset (Nodes V E n)) : Finset V :=
  univ.filter (fun v => Sum.inl v ∈ U)

omit [Fintype E] in
@[simp] theorem mem_originals {U : Finset (Nodes V E n)} {v : V} :
    v ∈ originals U ↔ Sum.inl v ∈ U := by simp [originals]

theorem subdivision_feasible (h : MixedLP g r x y q) (n : ℕ) :
    Feasible (subdivide g n) (Sum.inl r) (fun t => x t.1) (height n q y) := by
  refine ⟨(fun t => h.x0 t.1), ?_, ?_, h.root, ?_⟩
  · rintro (v|t)
    · exact h.y0 v
    · exact h.q0 t.1
  · rintro (v|t)
    · exact h.y1 v
    · exact (h.qa t.1).trans (h.y1 _)
  intro U hr u hu
  let f : E → ℕ → Bool := fun e i => decide (site g n e i ∈ U)
  have he : Ends g n (originals U) f := by
    intro e
    simp [f,site] <;> rfl
  have hro : r ∉ originals U := by simpa
  unfold mass
  rw [subdivision_cut _ _ (fun e _ => x e) (fun _ _ => rfl) f (fun _ _ _ => rfl)]
  cases u with
  | inl v => exact (liftLP h n).cover _ hro _ he _ (mem_originals.mpr hu)
  | inr t =>
    apply (liftLP h n).internal _ hro _ he t.1 t.2.val t.2.isLt
    simpa [f,site,t.2.isLt] using hu

theorem subdivision_lp (hn : 0 < n) (c p : E → ℚ) (π : V → ℚ) :
    lp (splitCost n c) (splitPenalty n p π) (height n q y) (fun t => x t.1) =
      mixedValue c p π x y q := by
  rw [← lift_value hn]
  unfold lp cost chainValue
  rw [sum_split, sum_pair_fin (n+1) _ (fun e _ => (c e / (n+1)) * x e)
    (fun _ _ => rfl), sum_pair_fin n _ (fun e _ => (1 - q e) * (p e / n))
    (fun _ _ => rfl)]
  simp only [height, splitPenalty]
  ring


/-! ## Integral decoding via minimum link multiplicities -/

def subShore (n : ℕ) (S : Finset V) (f : E → ℕ → Bool) : Finset (Nodes V E n) :=
  univ.filter (fun t => (match t with
    | Sum.inl v => decide (v ∈ S)
    | Sum.inr u => f u.1 (u.2.val+1)) = true)

@[simp] theorem orig_shore {S : Finset V} {f : E → ℕ → Bool} {v : V} :
    Sum.inl v ∈ subShore n S f ↔ v ∈ S := by simp [subShore]

def flatten (z : Links E n → ℕ) (e : E) (i : ℕ) : ℕ :=
  if h : i ≤ n then z (e, ⟨i,Nat.lt_succ_of_le h⟩) else 0

def visited (U : Finset (Nodes V E n)) (e : E) : Finset ℕ :=
  (range n).filter (fun i => ∃ hi : i < n, Sum.inr (e, ⟨i,hi⟩) ∈ U)

variable {U : Finset (Nodes V E n)} {z : Links E n → ℕ}

omit [Fintype V] [Fintype E] in
theorem visited_sub (U : Finset (Nodes V E n)) (e : E) :
    visited U e ⊆ range n := filter_subset _ _

theorem shore_cut (z : Links E n → ℕ) {S : Finset V} {f : E → ℕ → Bool}
    (hf : Ends g n S f) :
    ∑ t ∈ (subdivide g n).cut (subShore n S f), z t = Cross n (flatten z) f := by
  apply subdivision_cut
  · intro e i
    simp [flatten, Nat.le_of_lt_succ i.isLt]
  intro e i hi
  cases i with
  | zero => simp [site,(hf e).1]
  | succ i =>
    by_cases h : i < n
    · simp [site,h,subShore]
    · have he : i = n := by omega
      subst i
      simp [site,(hf e).2]

theorem internal_cut (ht : Tour (subdivide g n) (Sum.inl r) U z) (e : E)
    (F : ℕ → Bool) (h0 : F 0 = false) (hn : F (n+1) = false)
    (i : ℕ) (hi : i ∈ visited U e) (hf : F (i+1) = true) :
    2 ≤ along n (flatten z e) F := by
  obtain ⟨_,hi',hu⟩ := mem_filter.mp hi
  let f : E → ℕ → Bool := fun d => if d = e then F else fun _ => false
  let S := subShore n (∅ : Finset V) f
  have he : Ends g n ∅ f := by
    intro d
    by_cases h : d = e <;> simp [f,h,h0,hn]
  have hsum : ∑ t ∈ (subdivide g n).cut S, z t = along n (flatten z e) F := by
    rw [shore_cut z he, Cross, sum_eq_single_of_mem e (mem_univ _)]
    · simp [f]
    · intro d _ hd
      simp [f,hd,along]
  have hc := ht.conn S (by simp [S]) _ (by simp [S,subShore,f,hf]) hu
  have hev := ht.even S
  rw [hsum] at hc hev
  obtain ⟨k,hk⟩ := hev
  omega

theorem active_end (ht : Tour (subdivide g n) (Sum.inl r) U z) (e : E)
    (hk : (visited U e).card ≠ 0) :
    g.a e ∈ originals U ∨ g.b e ∈ originals U := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hk)
  have hil := mem_range.mp (visited_sub _ _ hi)
  have he := internal_cut ht e (strip 0 n) (by simp [strip]) (by simp [strip])
    i hi (by simp [strip,Nat.succ_le_of_lt hil])
  rw [along_strip (Nat.zero_le n) le_rfl (by omega)] at he
  by_cases ha : 0 < flatten z e 0
  · left
    simp [flatten] at ha
    exact mem_originals.mpr (ht.supp _ ha).1
  right
  have hb : 0 < flatten z e n := by omega
  simp [flatten] at hb
  have hbb := (ht.supp _ hb).2
  simpa [subdivide,site] using hbb

def LeastLinks (z : Links E n → ℕ) (j : E → ℕ) : Prop :=
  ∀ e, j e ≤ n ∧ ∀ i ≤ n, flatten z e (j e) ≤ flatten z e i

omit [Fintype E] [DecidableEq E] in
theorem least_links (z : Links E n → ℕ) : ∃ j, LeastLinks z j := by
  have hi : ∀ e, ∃ k, k ≤ n ∧ ∀ i ≤ n, flatten z e k ≤ flatten z e i := by
    intro e
    obtain ⟨k,hk,h⟩ := exists_min_image (range (n+1)) (flatten z e)
      ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
    exact ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),
      fun i hi => h i (mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  exact Classical.skolem.mp hi

def through (z : Links E n → ℕ) (j : E → ℕ) (e : E) := flatten z e (j e)

theorem through_tour (ht : Tour (subdivide g n) (Sum.inl r) U z)
    {j : E → ℕ} (hj : LeastLinks z j) : Tour g r (originals U) (through z j) := by
  have hs : ∀ S : Finset V, ∃ T : Finset (Nodes V E n),
      (∀ v, Sum.inl v ∈ T ↔ v ∈ S) ∧
        ∑ t ∈ (subdivide g n).cut T, z t = ∑ e ∈ g.cut S, through z j e := by
    intro S
    let f : E → ℕ → Bool :=
      fun e => once (decide (g.a e ∈ S)) (decide (g.b e ∈ S)) (j e)
    have he : Ends g n S f := by
      intro e
      simp [f,once, not_le.mpr (Nat.lt_succ_of_le (hj e).1)]
    refine ⟨subShore n S f, fun _ => orig_shore, ?_⟩
    rw [shore_cut z he, Cross, Graph.cut, sum_filter]
    apply sum_congr rfl
    intro e _
    rw [show f e = _ from rfl, along_once (hj e).1]
    by_cases ha : g.a e ∈ S <;> by_cases hb : g.b e ∈ S <;> simp [ha,hb,through]
  refine ⟨mem_originals.mpr ht.root, ?_, ?_, ?_⟩
  · intro e he
    have ha := lt_of_lt_of_le he ((hj e).2 0 (Nat.zero_le _))
    have hb := lt_of_lt_of_le he ((hj e).2 n le_rfl)
    simp [flatten] at ha hb
    refine ⟨mem_originals.mpr (ht.supp _ ha).1, ?_⟩
    simpa [subdivide,site] using (ht.supp _ hb).2
  · intro S hr v hv hv'
    obtain ⟨T,hm,he⟩ := hs S
    rw [← he]
    exact ht.conn T (fun h => hr ((hm _).mp h)) _ ((hm _).mpr hv) (mem_originals.mp hv')
  · intro S
    obtain ⟨T,_,he⟩ := hs S
    rw [← he]
    exact ht.even T

omit [DecidableEq E] in
/-- Insert pairs of copies of selected edges at a visited endpoint. -/
theorem insert_detours {W : Finset V} {w : E → ℕ} (ht : Tour g r W w)
    (d : E → ℕ) (hd : ∀ e, 0 < d e → g.a e ∈ W ∨ g.b e ∈ W) :
    ∃ W', W ⊆ W' ∧ Tour g r W' (fun e => w e + 2 * d e) := by
  let W' := univ.filter (fun v => v ∈ W ∨
    ∃ e, 0 < d e ∧ (g.a e = v ∨ g.b e = v))
  have hs : W ⊆ W' := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,Or.inl hv⟩
  refine ⟨W', hs, hs ht.root, ?_, ?_, ?_⟩
  · intro e he
    by_cases hw : 0 < w e
    · exact ⟨hs (ht.supp e hw).1, hs (ht.supp e hw).2⟩
    have hpos : 0 < d e := by omega
    exact ⟨mem_filter.mpr ⟨mem_univ _,Or.inr ⟨e,hpos,Or.inl rfl⟩⟩,
      mem_filter.mpr ⟨mem_univ _,Or.inr ⟨e,hpos,Or.inr rfl⟩⟩⟩
  · intro S hr v hv hv'
    rw [sum_add_distrib, ← mul_sum]
    by_cases h : ∃ t ∈ S, t ∈ W
    · obtain ⟨t,hts,htw⟩ := h
      exact add_pos_of_pos_of_nonneg (ht.conn S hr t hts htw) (Nat.zero_le _)
    have hmiss : ∀ t ∈ W, t ∉ S := fun t htw hts => h ⟨t,hts,htw⟩
    rcases (mem_filter.mp hv').2 with hw|⟨e,he,hv''⟩
    · exact False.elim (hmiss _ hw hv)
    have hx : e ∈ g.cut S := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases hd e he with ha|hb
      · have ho := hmiss _ ha
        rcases hv'' with h'|h'
        · exact False.elim (ho (h'.symm ▸ hv))
        · exact Or.inr ⟨h'.symm ▸ hv,ho⟩
      · have ho := hmiss _ hb
        rcases hv'' with h'|h'
        · exact Or.inl ⟨h'.symm ▸ hv,ho⟩
        · exact False.elim (ho (h'.symm ▸ hv))
    have hle : d e ≤ ∑ t ∈ g.cut S, d t :=
      single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hx
    omega
  · intro S
    rw [sum_add_distrib, ← mul_sum]
    exact (ht.even S).add ⟨∑ e ∈ g.cut S, d e, two_mul _⟩

def turn (w k : ℕ) (c p : ℚ) : ℕ :=
  if w = 0 ∧ k ≠ 0 ∧ 2*c ≤ p then 1 else 0

def decode (U : Finset (Nodes V E n)) (z : Links E n → ℕ)
    (j : E → ℕ) (c p : E → ℚ) (e : E) :=
  through z j e + 2 * turn (through z j e) (visited U e).card (c e) (p e)

theorem decode_tour (ht : Tour (subdivide g n) (Sum.inl r) U z)
    {j : E → ℕ} (hj : LeastLinks z j) (c p : E → ℚ) :
    ∃ W, originals U ⊆ W ∧ Tour g r W (decode U z j c p) := by
  apply insert_detours (through_tour ht hj)
  intro e he
  unfold turn at he
  split at he
  · next h => exact active_end ht e h.2.1
  · omega

/-! ## Comparison of decoded and subdivided costs -/

def charge (c p : ℚ) (w : ℕ) := c * (w : ℚ) + if w = 0 then p else 0

def previous (n total k : ℕ) (c p : ℚ) :=
  c / (n+1 : ℚ) * total + (1 - (k : ℚ)/n) * p

theorem excursion_inequality {c p : ℚ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    {n k total w : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (hthrough : (n+1)*w ≤ total) (hzero : w = 0 → 2*k ≤ total) :
    n * charge c p (w + 2*turn w k c p) ≤
      ((n : ℚ) + 1) * previous n total k c p := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hk' : (k : ℚ) ≤ n := by exact_mod_cast hk
  have hproj : 0 ≤ 1 - (k : ℚ) / n :=
    sub_nonneg.mpr ((div_le_iff₀ hn').mpr (by simpa))
  have hex : ((n : ℚ) + 1) * previous n total k c p =
      c * total + ((n : ℚ)-k)*p + (1 - (k : ℚ)/n)*p := by
    unfold previous
    field_simp
    ring
  rw [hex]
  apply le_add_of_le_of_nonneg _ (mul_nonneg hproj hp)
  by_cases hw : w = 0
  · have hh : 2 * (k : ℚ) ≤ total := by exact_mod_cast hzero hw
    have hl := mul_le_mul_of_nonneg_left hh hc
    by_cases h : k ≠ 0 ∧ 2*c ≤ p
    · simp [turn,hw,h,charge]
      linarith only [hl,mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hk')]
    · simp [turn,hw,h,charge]
      by_cases hk0 : k = 0
      · subst k
        simp at hl ⊢
        exact hl
      have hcp : p ≤ 2*c := le_of_not_ge (fun hh => h ⟨hk0, hh⟩)
      linarith only [hl,mul_le_mul_of_nonneg_left hcp (Nat.cast_nonneg (α := ℚ) k)]
  · have ht : ((n : ℚ)+1)*w ≤ total := by exact_mod_cast hthrough
    simp [turn,hw,charge]
    linarith only [mul_le_mul_of_nonneg_left ht hc,
      mul_nonneg (sub_nonneg.mpr hk') hp,mul_nonneg hc (Nat.cast_nonneg (α := ℚ) w)]

def mixedIntegral (c p : E → ℚ) (π : V → ℚ) (W : Finset V) (w : E → ℕ) :=
  (∑ e, charge (c e) (p e) (w e)) + ∑ v, if v ∈ W then 0 else π v

def linkTotal (z : Links E n → ℕ) (e : E) := ∑ i ∈ range (n+1), flatten z e i

omit [Fintype V] [Fintype E] in
theorem missed_sites (hn : 0 < n) (U : Finset (Nodes V E n)) (e : E) (p : ℚ) :
    (∑ i ∈ range n, if i ∈ visited U e then (0 : ℚ) else p/n) =
      (1 - ((visited U e).card : ℚ)/n) * p := by
  let I := visited U e
  have hI : I ⊆ range n := visited_sub _ _
  have hev : ∑ i ∈ range n, (if i ∈ I then p/n else (0 : ℚ)) =
      (I.card : ℚ) * (p/n) := by
    rw [← sum_filter, show (range n).filter (· ∈ I) = I by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hI h,h⟩⟩,sum_const,nsmul_eq_mul]
  calc (∑ i ∈ range n, if i ∈ I then (0 : ℚ) else p/n) =
        ∑ i ∈ range n, (p/n - (if i ∈ I then p/n else 0)) := by
          apply sum_congr rfl
          intro i _
          by_cases h : i ∈ I <;> simp [h]
       _ = (1 - (I.card : ℚ)/n) * p := by
          rw [sum_sub_distrib,hev,sum_const,nsmul_eq_mul,card_range]
          field_simp
          try ring

theorem subdivision_value (hn : 0 < n) (U : Finset (Nodes V E n)) (z : Links E n → ℕ)
    (c p : E → ℚ) (π : V → ℚ) :
    value (splitCost n c) (splitPenalty n p π) U z =
      (∑ e, previous n (linkTotal z e) (visited U e).card (c e) (p e)) +
      ∑ v, if v ∈ originals U then 0 else π v := by
  have ht : cost (splitCost n c) (counts z) =
      ∑ e, c e / (n+1 : ℚ) * (linkTotal z e : ℚ) := by
    unfold cost linkTotal
    simp only [Nat.cast_sum, mul_sum]
    apply sum_pair_fin
    intro e i
    simp [splitCost,counts,flatten,Nat.le_of_lt_succ i.isLt]
  have hp : (∑ t : E × Fin n, if Sum.inr t ∈ U then (0 : ℚ)
      else splitPenalty n p π (Sum.inr t)) =
      ∑ e, (1 - ((visited U e).card : ℚ)/n) * p e := by
    simp_rw [← missed_sites hn U]
    apply sum_pair_fin
    intro e i
    simp [visited,i.isLt,splitPenalty]
  unfold value previous
  rw [ht,sum_split,hp,sum_add_distrib]
  simp only [mem_originals,splitPenalty]
  ring

theorem decode_cost (hn : 0 < n) (ht : Tour (subdivide g n) (Sum.inl r) U z)
    {j : E → ℕ} (hj : LeastLinks z j) {W : Finset V} (hs : originals U ⊆ W)
    {c p : E → ℚ} {π : V → ℚ} (hc : ∀ e, 0 ≤ c e) (hp : ∀ e, 0 ≤ p e)
    (hv : ∀ v, 0 ≤ π v) :
    n * mixedIntegral c p π W (decode U z j c p) ≤
      ((n : ℚ)+1) * value (splitCost n c) (splitPenalty n p π) U z := by
  rw [subdivision_value hn,mixedIntegral,mul_add,mul_add]
  apply add_le_add
  · rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro e _
    have hm : (n+1) * through z j e ≤ linkTotal z e := by
      calc (n+1) * through z j e = ∑ _i ∈ range (n+1), through z j e := by simp
           _ ≤ linkTotal z e := sum_le_sum fun i hi =>
              (hj e).2 i (Nat.le_of_lt_succ (mem_range.mp hi))
    have hk : (visited U e).card ≤ n := by
      simpa using card_le_card (visited_sub U e)
    apply excursion_inequality (hc e) (hp e) hn hk hm
    intro hz
    exact excursion_count (hj e).1 _ hz _ (visited_sub U e) (internal_cut ht e)
  · apply mul_le_mul (b := (n : ℚ)+1) (by linarith)
    · apply sum_le_sum
      intro v _
      by_cases h : v ∈ originals U
      · simp [h,hs h]
      · by_cases hw : v ∈ W <;> simp [h,hw,hv v]
    · apply sum_nonneg
      intro v _
      split <;> first | exact le_rfl | exact hv v
    · positivity

/-- The vertex-only guarantee, uniform over finite graphs and feasible LP points. -/
def VertexBound (α : ℚ) : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Graph A B) (o : A) (c : B → ℚ) (π : A → ℚ) (x : B → ℚ) (y : A → ℚ),
    (∀ e, 0 ≤ c e) → (∀ v, 0 ≤ π v) → Feasible G o x y →
    ∃ W w, Tour G o W w ∧ value c π W w ≤ α * lp c π y x

/-- The same guarantee with both vertex and edge penalties. -/
def MixedBound (α : ℚ) : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Graph A B) (o : A) (c p : B → ℚ) (π : A → ℚ)
    (x : B → ℚ) (y : A → ℚ) (q : B → ℚ),
    (∀ e, 0 ≤ c e) → (∀ e, 0 ≤ p e) → (∀ v, 0 ≤ π v) → MixedLP G o x y q →
    ∃ W w, Tour G o W w ∧ mixedIntegral c p π W w ≤ α * mixedValue c p π x y q

/-- Section 8.1 transfer, with m = n+1. -/
theorem subdivision_transfer {α : ℚ} (ha : VertexBound α) (hn : 0 < n) :
    MixedBound (α * ((n : ℚ)+1)/n) := by
  intro V E _ _ _ _ g r c p π x y q hc hp hv h
  have hc' : ∀ t, 0 ≤ splitCost n c t :=
    fun t => div_nonneg (hc _) (by positivity)
  have hp' : ∀ t, 0 ≤ splitPenalty n p π t := by
    rintro (v|t)
    · exact hv v
    · exact div_nonneg (hp _) (by positivity)
  obtain ⟨U,z,ht,hu⟩ := ha _ _ _ _ _ _ _ _ hc' hp' (subdivision_feasible h n)
  rw [subdivision_lp hn] at hu
  obtain ⟨j,hj⟩ := least_links z
  obtain ⟨W,hs,hw⟩ := decode_tour ht hj c p
  refine ⟨W,decode U z j c p,hw,?_⟩
  have hs' := (decode_cost hn ht hj hs hc hp hv).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℚ))).mpr
  linarith only [hs']

omit [DecidableEq E] in
theorem mixed_nonneg {c p : E → ℚ} {π : V → ℚ}
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ e, 0 ≤ p e) (hv : ∀ v, 0 ≤ π v)
    (h : MixedLP g r x y q) : 0 ≤ mixedValue c p π x y q := by
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact sum_nonneg (fun e _ => mul_nonneg (hc e) (h.x0 e))
  · exact sum_nonneg (fun e _ => mul_nonneg (sub_nonneg.mpr
      ((h.qa e).trans (h.y1 _))) (hp e))
  · exact sum_nonneg (fun v _ => mul_nonneg (sub_nonneg.mpr (h.y1 v)) (hv v))

theorem MixedBound.mono {α β : ℚ} (ha : MixedBound α) (h : α ≤ β) : MixedBound β := by
  intro V E _ _ _ _ g r c p π x y q hc hp hv hf
  obtain ⟨W,w,ht,hu⟩ := ha _ _ g r c p π x y q hc hp hv hf
  exact ⟨W,w,ht,hu.trans (mul_le_mul_of_nonneg_right h (mixed_nonneg hc hp hv hf))⟩

theorem strict_constant {ε : ℚ} (he : 0 < ε) {n : ℕ} (hn : 108/ε^3 ≤ (n : ℚ)) :
    (3/2 - ε^3/24) * ((n : ℚ)+1)/n ≤ 3/2 - ε^3/36 := by
  have hn' : 0 < (n : ℚ) := lt_of_lt_of_le (by positivity) hn
  have he' : 0 < ε^3 := by positivity
  apply (div_le_iff₀ hn').mpr
  linarith only [(div_le_iff₀ he').mp hn,he']

theorem strict_transfer {ε : ℚ} (he : 0 < ε) (h : VertexBound (3/2 - ε^3/24)) :
    MixedBound (3/2 - ε^3/36) := by
  let n := ⌈108/ε^3⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hle : 108/ε^3 ≤ (n : ℚ) := Nat.ceil_le.mp le_rfl
  exact MixedBound.mono (subdivision_transfer h hn) (strict_constant he hle)

/-! ## Passing to all m: there is a minimizing integral solution -/

/-- Remove pairs of copies, preserving support and parity. -/
def shrink (k : ℕ) : Fin 3 :=
  ⟨if k = 0 then 0 else if k % 2 = 0 then 2 else 1, by split_ifs <;> decide⟩

theorem shrink_props (k : ℕ) : ((shrink k).val = 0 ↔ k = 0) ∧
    (shrink k).val ≤ k ∧ ∃ t, k = (shrink k).val + 2*t := by
  unfold shrink
  dsimp only
  split_ifs
  · exact ⟨by simp_all,by omega,0,by omega⟩
  · exact ⟨by simp_all,by omega,(k-2)/2,by omega⟩
  · exact ⟨by simp_all,by omega,(k-1)/2,by omega⟩

omit [DecidableEq E] [Fintype V] in
theorem shrink_tour {W : Finset V} {w : E → ℕ} (ht : Tour g r W w) :
    Tour g r W (fun e => (shrink (w e)).val) := by
  refine ⟨ht.root, ?_, ?_, ?_⟩
  · intro e he
    exact ht.supp e (lt_of_lt_of_le he (shrink_props _).2.1)
  · intro S hr v hv hv'
    by_contra h
    have hz : ∀ e ∈ g.cut S, w e = 0 := by
      intro e he
      apply (shrink_props _).1.mp
      have hh := single_le_sum (f := fun t => (shrink (w t)).val)
        (fun _ _ => Nat.zero_le _) he
      exact Nat.eq_zero_of_le_zero (hh.trans (le_of_not_gt h))
    exact (ne_of_gt (ht.conn S hr v hv hv')) (sum_eq_zero hz)
  · intro S
    have h : ∀ e, ∃ t, w e = (shrink (w e)).val + 2*t :=
      fun e => (shrink_props _).2.2
    obtain ⟨t,he⟩ := Classical.skolem.mp h
    have hsum : ∑ e ∈ g.cut S, w e =
        (∑ e ∈ g.cut S, (shrink (w e)).val) + 2 * ∑ e ∈ g.cut S, t e := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun e _ => he e
    have heven := Nat.even_iff.mp (ht.even S)
    rw [hsum] at heven
    apply Nat.even_iff.mpr
    omega

omit [DecidableEq E] in
theorem shrink_cost (W : Finset V) (w : E → ℕ) {c : E → ℚ} (p : E → ℚ)
    (π : V → ℚ) (hc : ∀ e, 0 ≤ c e) :
    mixedIntegral c p π W (fun e => (shrink (w e)).val) ≤
      mixedIntegral c p π W w := by
  apply add_le_add_left
  apply sum_le_sum
  intro e _
  unfold charge
  simp only [(shrink_props (w e)).1]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (shrink_props _).2.1) (hc _)) _

theorem mixed_optimum (g : Graph V E) (r : V) {c : E → ℚ} (p : E → ℚ)
    (π : V → ℚ) (hc : ∀ e, 0 ≤ c e) :
    ∃ W w, Tour g r W w ∧ ∀ W' w', Tour g r W' w' →
      mixedIntegral c p π W w ≤ mixedIntegral c p π W' w' := by
  classical
  let T := (univ : Finset (Finset V × (E → Fin 3))).filter
    (fun t => Tour g r t.1 (fun e => (t.2 e).val))
  let C := fun t : Finset V × (E → Fin 3) =>
    mixedIntegral c p π t.1 (fun e => (t.2 e).val)
  have ht : T.Nonempty := by
    refine ⟨({r},fun _ => 0),mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    refine ⟨mem_singleton_self _,?_,?_,?_⟩
    · simp
    · intro S hr v hv hv'
      exact False.elim (hr ((mem_singleton.mp hv') ▸ hv))
    · simp
  obtain ⟨t,ht',he⟩ := exists_min_image T C ht
  refine ⟨t.1,fun e => (t.2 e).val,(mem_filter.mp ht').2,?_⟩
  intro W w h
  exact (he (W,fun e => shrink (w e)) (mem_filter.mpr
    ⟨mem_univ _,shrink_tour h⟩)).trans (shrink_cost W w p π hc)

theorem limit_ratio {X A : ℚ}
    (h : ∀ n : ℕ, 0 < n → X ≤ A * ((n : ℚ)+1)/n) : X ≤ A := by
  by_contra! hgt
  have hd : 0 < X - A := sub_pos.mpr hgt
  let n := ⌈A / (X - A)⌉₊ + 1
  have hn : 0 < n := Nat.zero_lt_succ _
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hr : A / (X - A) < (n : ℚ) :=
    lt_of_le_of_lt (Nat.ceil_le.mp (le_refl ⌈A / (X - A)⌉₊))
      (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  linarith only [(div_lt_iff₀ hd).mp hr,(le_div_iff₀ hn').mp (h n hn)]

theorem mixed_of_vertex {α : ℚ} (h : VertexBound α) : MixedBound α := by
  intro V E _ _ _ _ g r c p π x y q hc hp hv hf
  obtain ⟨W,w,ht,ho⟩ := mixed_optimum g r p π hc
  refine ⟨W,w,ht,limit_ratio ?_⟩
  intro n hn
  obtain ⟨W',w',ht',hw'⟩ := subdivision_transfer h hn V E g r c p π x y q hc hp hv hf
  refine (ho _ _ ht').trans (hw'.trans ?_)
  exact le_of_eq (by ring)

/-! ## The zero-length leaf reduction and equality of gap bounds

A leaf is added even at the root; its LP penalty is zero because the
root has height one, and its edge can be traversed for free.
-/

def EdgeBound (α : ℚ) : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Graph A B) (o : A) (c p : B → ℚ) (x : B → ℚ) (y : A → ℚ) (q : B → ℚ),
    (∀ e, 0 ≤ c e) → (∀ e, 0 ≤ p e) → MixedLP G o x y q →
    ∃ W w, Tour G o W w ∧
      mixedIntegral c p (fun _ => 0) W w ≤ α * mixedValue c p (fun _ => 0) x y q

theorem edge_of_mixed {α : ℚ} (h : MixedBound α) : EdgeBound α := by
  intro V E _ _ _ _ g r c p x y q hc hp hf
  exact h _ _ g r c p _ x y q hc hp (fun _ => le_rfl) hf

def leaves (g : Graph V E) : Graph (V ⊕ V) (E ⊕ V) where
  a := Sum.elim (fun e => Sum.inl (g.a e)) Sum.inl
  b := Sum.elim (fun e => Sum.inl (g.b e)) Sum.inr

def leafCost (c : E → ℚ) : E ⊕ V → ℚ := Sum.elim c (fun _ => 0)
def leafPrize (π : V → ℚ) : E ⊕ V → ℚ := Sum.elim (fun _ => 0) π
def leafHeight (y : V → ℚ) : V ⊕ V → ℚ := Sum.elim y y
def leafCapacity (x : E → ℚ) (y : V → ℚ) : E ⊕ V → ℚ :=
  Sum.elim x (fun v => 2 * y v)
def old (S : Finset (V ⊕ V)) := univ.filter (fun v => Sum.inl v ∈ S)

@[simp] theorem mem_old (S : Finset (V ⊕ V)) (v : V) :
    v ∈ old S ↔ Sum.inl v ∈ S := by simp [old]

theorem leaves_cut {R : Type} [AddCommMonoid R] (g : Graph V E)
    (S : Finset (V ⊕ V)) (z : E ⊕ V → R) :
    ∑ d ∈ (leaves g).cut S, z d =
    (∑ e ∈ g.cut (old S), z (Sum.inl e)) +
      ∑ v, if (Sum.inl v ∈ S ∧ Sum.inr v ∉ S) ∨ (Sum.inr v ∈ S ∧ Sum.inl v ∉ S)
        then z (Sum.inr v) else 0 := by
  unfold Graph.cut
  rw [sum_filter,sum_split,sum_filter]
  simp [leaves] <;> rfl

theorem leaves_feasible (h : Feasible g r x y) :
    MixedLP (leaves g) (Sum.inl r) (leafCapacity x y) (leafHeight y) (leafPrize y) := by
  refine ⟨?_,?_,?_,h.hyr,?_,?_,?_,?_,?_⟩
  · rintro (e|v)
    · exact h.hx _
    · exact mul_nonneg (by norm_num) (h.hy0 _)
  · rintro (v|v) <;> exact h.hy0 _
  · rintro (v|v) <;> exact h.hy1 _
  · intro S hr t ht
    let m := fun v : V => if (Sum.inl v ∈ S ∧ Sum.inr v ∉ S) ∨
      (Sum.inr v ∈ S ∧ Sum.inl v ∉ S) then 2 * y v else 0
    have hm : ∀ v ∈ univ, 0 ≤ m v := by
      intro v _
      dsimp [m]
      split
      · exact mul_nonneg (by norm_num) (h.hy0 _)
      · exact le_rfl
    have hr' : r ∉ old S := by simpa
    unfold mass
    rw [leaves_cut]
    change 2 * leafHeight y t ≤ mass x (g.cut (old S)) + ∑ v, m v
    have hv (v : V) (hh : Sum.inl v ∈ S) :
        2 * y v ≤ mass x (g.cut (old S)) + ∑ u, m u :=
      le_add_of_le_of_nonneg (h.hcut _ hr' v ((mem_old _ _).mpr hh)) (sum_nonneg hm)
    cases t with
    | inl v => exact hv v ht
    | inr v =>
      by_cases hh : Sum.inl v ∈ S
      · exact hv v hh
      · apply le_add_of_nonneg_of_le (sum_nonneg (fun e _ => h.hx e))
        change 2 * y v ≤ ∑ u, m u
        exact (show 2*y v = m v by simp [m,ht,hh]).le.trans
          (single_le_sum hm (mem_univ v))
  · rintro (e|v)
    · exact le_rfl
    · exact h.hy0 _
  · rintro (e|v)
    · exact h.hx _
    · change y v ≤ 2*y v
      linarith [h.hy0 v]
  · rintro (e|v)
    · exact h.hy0 (g.a e)
    · exact le_rfl
  · rintro (e|v)
    · exact h.hy0 (g.b e)
    · exact le_rfl

theorem leaves_lp (c : E → ℚ) (π : V → ℚ) :
    mixedValue (leafCost c) (leafPrize π) (fun _ => 0) (leafCapacity x y)
      (leafHeight y) (leafPrize y) = lp c π y x := by
  unfold mixedValue cost lp
  simp [sum_split,leafCost,leafPrize,leafCapacity,cost]

def duplicate (S : Finset V) : Finset (V ⊕ V) :=
  univ.filter (fun t => Sum.elim id id t ∈ S)

theorem duplicate_cut (g : Graph V E) (S : Finset V) (z : E ⊕ V → ℕ) :
    ∑ e ∈ (leaves g).cut (duplicate S), z e = ∑ e ∈ g.cut S, z (Sum.inl e) := by
  have he : old (duplicate S) = S := by ext; simp [duplicate]
  rw [leaves_cut,he]
  simp [duplicate]

theorem leaves_tour {W : Finset (V ⊕ V)} {w : E ⊕ V → ℕ}
    (ht : Tour (leaves g) (Sum.inl r) W w) :
    Tour g r (old W) (fun e => w (Sum.inl e)) := by
  refine ⟨(mem_old _ _).mpr ht.root,?_,?_,?_⟩
  · intro e he
    have hh := ht.supp (Sum.inl e) he
    exact ⟨(mem_old _ _).mpr hh.1,(mem_old _ _).mpr hh.2⟩
  · intro S hr v hv hv'
    rw [← duplicate_cut]
    exact ht.conn _ (by simp [duplicate,hr]) (Sum.inl v)
      (by simp [duplicate,hv]) ((mem_old _ _).mp hv')
  · intro S
    rw [← duplicate_cut]
    exact ht.even _

theorem leaves_cost {W : Finset (V ⊕ V)} {w : E ⊕ V → ℕ}
    (ht : Tour (leaves g) (Sum.inl r) W w) (c : E → ℚ) {π : V → ℚ}
    (hp : ∀ v, 0 ≤ π v) :
    value c π (old W) (fun e => w (Sum.inl e)) ≤
      mixedIntegral (leafCost c) (leafPrize π) (fun _ => 0) W w := by
  unfold mixedIntegral value cost counts
  rw [sum_split]
  simp only [charge,leafCost,leafPrize,Sum.elim_inl,Sum.elim_inr,
    ite_self,zero_mul,zero_add,add_zero,sum_const_zero]
  apply add_le_add_right
  apply sum_le_sum
  intro v _
  by_cases hv : v ∈ old W
  · rw [ite_eq_left hv]
    split <;> first | exact hp _ | exact le_rfl
  have hw : w (Sum.inr v) = 0 := by
    apply Nat.eq_zero_of_not_pos
    exact fun h => hv ((mem_old _ _).mpr (ht.supp (Sum.inr v) h).1)
  simp [hw,hv]

theorem vertex_of_edge {α : ℚ} (h : EdgeBound α) : VertexBound α := by
  intro V E _ _ _ _ g r c π x y hc hp hf
  have hc' : ∀ e : E ⊕ V, 0 ≤ leafCost c e := by
    rintro (e|v)
    · exact hc _
    · exact le_rfl
  have hp' : ∀ e : E ⊕ V, 0 ≤ leafPrize π e := by
    rintro (e|v)
    · exact le_rfl
    · exact hp _
  obtain ⟨W,w,ht,hu⟩ := h _ _ _ _ _ _ _ _ _ hc' hp' (leaves_feasible hf)
  rw [leaves_lp] at hu
  exact ⟨_,_,leaves_tour ht,(leaves_cost ht c hp).trans hu⟩

/-- All three relaxations have the same set of rational gap upper bounds. -/
theorem equal_gap_bounds (α : ℚ) :
    (VertexBound α ↔ EdgeBound α) ∧ (EdgeBound α ↔ MixedBound α) :=
  ⟨⟨fun h => edge_of_mixed (mixed_of_vertex h), vertex_of_edge⟩,
   ⟨fun h => mixed_of_vertex (vertex_of_edge h), edge_of_mixed⟩⟩

end PCTSP.Edges
