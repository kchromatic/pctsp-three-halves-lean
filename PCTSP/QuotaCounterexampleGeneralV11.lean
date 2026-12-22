module

public import PCTSP.QuotaCounterexample
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Pairwise leaf extensions of the basic wrong-monotonicity example.
Both extra leaf populations are even. This proves the manuscript's
arbitrary decrease of the allowance, rather than only (1,2). -/
namespace PCTSP.QuotaCounterexampleGeneral
open Finset Model
open QuotaCounterexample (V E g T A C l J0 J2 fractional quotaEnergy)
set_option maxHeartbeats 1500000

abbrev Leaf (p q : ℕ) := Fin (2*p) ⊕ Fin (2*q)
abbrev VV (p q : ℕ) := V ⊕ Leaf p q
abbrev EE (p q : ℕ) := E ⊕ Leaf p q

def attach {p q : ℕ} : Leaf p q → V
  | .inl _ => 4
  | .inr _ => 5

def gg (p q : ℕ) : Graph (VV p q) (EE p q) :=
  ⟨Sum.elim (fun e => .inl (g.a e)) (fun e => .inl (attach e)),
    Sum.elim (fun e => .inl (g.b e)) Sum.inr⟩

def LL (p q : ℕ) : EE p q → ℚ := Sum.elim l (fun _ => 0)
def TT (p q : ℕ) : Finset (VV p q) := T.disjSum univ
def up {p q : ℕ} (S : Finset V) : Finset (VV p q) := S.disjSum ∅
def AA (p q : ℕ) := @up p q A
def CC (p q : ℕ) := @up p q C
def UU (p q : ℕ) : Finset (Finset (VV p q)) := {AA p q, CC p q}
def liftJ {p q : ℕ} (J : Finset E) : Finset (EE p q) := J.disjSum univ
def attached {p q : ℕ} (S : Finset V) : Finset (Leaf p q) :=
  univ.filter (fun i => attach i ∈ S)
def quota {p q : ℕ} (S : Finset (VV p q)) : ℚ :=
  if S = AA p q then 2*((p:ℚ)+1) else 2*((p:ℚ)+q+2)

variable {p q : ℕ}

theorem cut_up (S : Finset V) :
    (gg p q).cut (up S) = (g.cut S).disjSum (attached S) := by
  ext i
  cases i <;> simp [Contraction.mem_cut,gg,up,attached]

theorem cut_leaf (i : Leaf p q) :
    (gg p q).cut ({Sum.inr i} : Finset (VV p q)) = {Sum.inr i} := by
  ext j
  cases j <;> simp [Contraction.mem_cut,gg]

theorem attached_eq (S : Finset V) :
    (@attached p q S) =
      (if (4:V) ∈ S then univ else ∅).disjSum
        (if (5:V) ∈ S then univ else ∅) := by
  ext j
  cases j with
  | inl i =>
    rw [attached,mem_filter,inl_mem_disjSum]
    by_cases h : (4:V) ∈ S <;> simp [attach,h]
  | inr i =>
    rw [attached,mem_filter,inr_mem_disjSum]
    by_cases h : (5:V) ∈ S <;> simp [attach,h]

theorem attached_card (S : Finset V) :
    (@attached p q S).card =
      (if (4:V) ∈ S then 2*p else 0) +
      (if (5:V) ∈ S then 2*q else 0) := by
  rw [attached_eq,card_disjSum]
  split <;> split <;> simp_all

theorem count_up (J : Finset E) (S : Finset V) :
    Contraction.n (gg p q) (liftJ J) (up S) =
      Contraction.n g J S + (@attached p q S).card := by
  unfold Contraction.n
  rw [cut_up]
  have h : (@liftJ p q J) ∩ (g.cut S).disjSum (attached S) =
      (J ∩ g.cut S).disjSum (attached S) := by
    ext i
    cases i <;> simp [liftJ]
  rw [h,card_disjSum]

theorem term_count_up (S : Finset V) :
    (TT p q ∩ up S).card = (T ∩ S).card := by
  have h : TT p q ∩ up S = (T ∩ S).disjSum ∅ := by
    ext i
    cases i <;> simp [TT,up]
  rw [h,card_disjSum,card_empty,add_zero]

theorem lift_join {J : Finset E} (h : Join g T J) :
    Join (gg p q) (TT p q) (liftJ J) := by
  apply Contraction.of_singletons
  intro i
  cases i with
  | inl v =>
    have hv : ({Sum.inl v} : Finset (VV p q)) = up {v} := by ext x; cases x <;> simp [up]
    rw [hv,count_up,attached_card,term_count_up]
    have hh := h {v}
    change Contraction.n g J {v} % 2 = (T ∩ {v}).card % 2 at hh
    split <;> split <;> omega
  | inr i =>
    simp [Contraction.n,cut_leaf,liftJ,TT]

theorem forced_leaf {J : Finset (EE p q)} (h : Join (gg p q) (TT p q) J) (i : Leaf p q) :
    Sum.inr i ∈ J := by
  have hh := h {Sum.inr i}
  rw [cut_leaf] at hh
  by_contra hn
  simp [TT,hn] at hh

theorem join_lifted {J : Finset (EE p q)} (h : Join (gg p q) (TT p q) J) :
    J = liftJ J.toLeft ∧ Join g T J.toLeft := by
  have he : J.toRight = univ := by
    ext i
    simp [forced_leaf h i]
  have he' : J = liftJ J.toLeft := by
    rw [liftJ,← he,toLeft_disjSum_toRight]
  refine ⟨he',?_⟩
  intro S
  have hh := h (up S)
  change Contraction.n (gg p q) J (up S) % 2 = (TT p q ∩ up S).card % 2 at hh
  change Contraction.n g J.toLeft S % 2 = (T ∩ S).card % 2
  rw [he',count_up,attached_card,term_count_up] at hh
  split at hh <;> split at hh <;> omega

theorem cost_lift (J : Finset E) :
    cost (LL p q) (ind (liftJ J)) = cost l (ind J) := by
  simp [cost,LL,Fintype.sum_sum_type,ind,liftJ]

theorem mass_A (J : Finset E) :
    mass (ind (@liftJ p q J)) ((gg p q).cut (AA p q)) =
      mass (ind J) (g.cut A) + 2*(p:ℚ) := by
  rw [mass_ind,mass_ind,← Contraction.n,AA,count_up,attached_card,Contraction.n]
  simp [A]

theorem mass_C (J : Finset E) :
    mass (ind (@liftJ p q J)) ((gg p q).cut (CC p q)) =
      mass (ind J) (g.cut C) + 2*(p:ℚ)+2*(q:ℚ) := by
  rw [mass_ind,mass_ind,← Contraction.n,CC,count_up,attached_card,Contraction.n]
  simp [C]
  ring

theorem AA_ne_CC : AA p q ≠ CC p q := by
  intro he
  change A.disjSum (∅ : Finset (Leaf p q)) = C.disjSum ∅ at he
  exact (show A ≠ C by decide) ((disjSum_inj.mp he).1)

theorem score_lift (J : Finset E) :
    Quota.energy (gg p q) (LL p q) (UU p q) (fun _ => 1) quota (ind (liftJ J)) =
      quotaEnergy (ind J) := by
  unfold Quota.energy UU quotaEnergy
  rw [sum_insert (by simpa using (@AA_ne_CC p q)),sum_singleton,cost_lift,mass_A,mass_C]
  simp [quota,Ne.symm (@AA_ne_CC p q)]
  ring_nf

/-- Two original joins with their forced extra leaves. -/
def z (p q : ℕ) : EE p q → ℚ :=
  Interpolation.mix (ind (liftJ J0)) (ind (liftJ J2)) (1/2)

theorem base_join0 : Join g T J0 := by
  apply Contraction.of_singletons
  decide +kernel

theorem base_join2 : Join g T J2 := by
  apply Contraction.of_singletons
  decide +kernel

theorem z_feasible : EJ.Feas (gg p q) (TT p q) (z p q) := by
  have h := Interpolation.admissible_mix (Interpolation.admissible_ind (lift_join (p := p) (q := q) base_join0))
    (Interpolation.admissible_ind (lift_join (p := p) (q := q) base_join2)) (by norm_num : (0:ℚ) ≤ 1/2)
    (by norm_num : (1/2:ℚ) ≤ 1)
  exact ⟨fun e => (h.1 e).1,h.2⟩

theorem fractional_score :
    Quota.energy (gg p q) (LL p q) (UU p q) (fun _ => 1) quota (z p q) = 3 := by
  unfold Quota.energy UU z
  rw [sum_insert (by simpa using (@AA_ne_CC p q)),sum_singleton]
  simp only [one_mul]
  rw [Interpolation.cost_mix,Interpolation.mass_mix,Interpolation.mass_mix,
    cost_lift,cost_lift,mass_A,mass_A,mass_C,mass_C]
  have c0 : cost l (ind J0) = 0 := by decide +kernel
  have c2 : cost l (ind J2) = 4 := by decide +kernel
  have a0 : mass (ind J0) (g.cut A) = 4 := by decide +kernel
  have a2 : mass (ind J2) (g.cut A) = 2 := by decide +kernel
  have b0 : mass (ind J0) (g.cut C) = 6 := by decide +kernel
  have b2 : mass (ind J2) (g.cut C) = 2 := by decide +kernel
  rw [c0,c2,a0,a2,b0,b2]
  simp only [quota,ite_true,ite_eq_right (Ne.symm (@AA_ne_CC p q)),eq_self]
  rw [show (1-1/2:ℚ)*(4+2*p)+(1/2)*(2+2*p)-2*((p:ℚ)+1)=1 by ring,
      show (1-1/2:ℚ)*(6+2*p+2*q)+(1/2)*(2+2*p+2*q)-2*((p:ℚ)+q+2)=0 by ring]
  norm_num

theorem integral_score (J : Finset (EE p q)) (h : Join (gg p q) (TT p q) J) :
    Quota.energy (gg p q) (LL p q) (UU p q) (fun _ => 1) quota (ind J) = 4 := by
  obtain ⟨he,hj⟩ := join_lifted h
  rw [he,score_lift]
  exact QuotaCounterexample.integral_value _ hj

theorem AA_singleton : AA p q = {Sum.inl (4:V)} := by
  ext i
  cases i <;> simp [AA,up,A]

theorem CC_pair : CC p q = {Sum.inl (4:V),Sum.inl (5:V)} := by
  ext i
  cases i <;> simp [CC,up,C]

theorem lengths_nonneg (e : EE p q) : 0 ≤ LL p q e := by
  cases e with
  | inl e => exact QuotaCounterexample.geometry.1 e
  | inr i => simp [LL]

theorem geometry :
    AA p q ⊂ CC p q ∧
    (∀ S ∈ UU p q, S.Nonempty ∧ Disjoint (TT p q) S) ∧
    (∀ S ∈ UU p q, ∀ R ∈ UU p q, S ⊆ R ∨ R ⊆ S ∨ Disjoint S R) ∧
    Contraction.FreeInterior (gg p q) (UU p q) (LL p q) := by
  have hsub : AA p q ⊂ CC p q := by
    rw [AA_singleton,CC_pair]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨by simp,?_⟩
    intro he
    have h5 : Sum.inl (5:V) ∈ ({Sum.inl (4:V),Sum.inl (5:V)} : Finset (VV p q)) := by simp
    rw [← he] at h5
    simp at h5
  refine ⟨hsub,?_,?_,?_⟩
  · intro S h
    simp only [UU,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · rw [AA_singleton]
      simp [TT,T]
    · rw [CC_pair]
      simp [TT,T,disjoint_insert_right]
  · intro S hS R hR
    simp only [UU,mem_insert,mem_singleton] at hS hR
    rcases hS with rfl|rfl <;> rcases hR with rfl|rfl
    · exact Or.inl (Subset.rfl)
    · exact Or.inl hsub.le
    · exact Or.inr (Or.inl hsub.le)
    · exact Or.inl (Subset.rfl)
  · intro X hX S hs hn
    simp only [UU,mem_insert,mem_singleton] at hX
    rcases hX with rfl|rfl
    · rw [AA_singleton] at hs
      exact (hn.ne_empty (eq_empty_of_ssubset_singleton hs)).elim
    · rw [CC_pair] at hs ⊢
      obtain ⟨x,hx⟩ := hn
      obtain ⟨y,hy,hny⟩ := exists_of_ssubset hs
      have hxC := (Finset.ssubset_iff_subset_ne.mp hs).1 hx
      simp only [mem_insert,mem_singleton] at hxC hy
      refine ⟨Sum.inl (4:E),?_,?_,?_,?_⟩
      · apply Contraction.mem_cut.mpr
        change ((Sum.inl (4:V) ∈ S ∧ Sum.inl (5:V) ∉ S) ∨
          (Sum.inl (5:V) ∈ S ∧ Sum.inl (4:V) ∉ S))
        rcases hxC with rfl|rfl <;> rcases hy with rfl|rfl
        · exact (hny hx).elim
        · exact Or.inl ⟨hx,hny⟩
        · exact Or.inr ⟨hx,hny⟩
        · exact (hny hx).elim
      · change Sum.inl (4:V) ∈ _
        simp
      · change Sum.inl (5:V) ∈ _
        simp
      · change l (4:E) = 0
        decide +kernel

theorem graph_data : (∀ e : EE p q, (gg p q).a e ≠ (gg p q).b e) ∧ Even (TT p q).card := by
  constructor
  · intro e
    cases e with
    | inl e =>
      simpa [gg] using QuotaCounterexample.graph_data.1 e
    | inr i => simp [gg]
  · have hb : T.card = 6 := by decide
    simp only [TT,card_disjSum,card_univ,Fintype.card_sum,Fintype.card_fin,hb]
    exact ⟨3+p+q,by omega⟩

theorem connected : Connected (gg p q) := by
  intro S hs hun
  by_contra hn
  have sameEnd (e : EE p q) : (gg p q).a e ∈ S ↔ (gg p q).b e ∈ S := by
    by_cases ha : (gg p q).a e ∈ S <;> by_cases hb : (gg p q).b e ∈ S
    · simp [ha,hb]
    · exact (hn ⟨e,Contraction.mem_cut.mpr (Or.inl ⟨ha,hb⟩)⟩).elim
    · exact (hn ⟨e,Contraction.mem_cut.mpr (Or.inr ⟨hb,ha⟩)⟩).elim
    · simp [ha,hb]
  have hbase : S.toLeft = ∅ ∨ S.toLeft = univ := by
    by_contra h
    push Not at h
    obtain ⟨e,he⟩ := QuotaCounterexample.connected S.toLeft h.1 h.2
    have hm := sameEnd (Sum.inl e)
    have hmem : g.a e ∈ S.toLeft ↔ g.b e ∈ S.toLeft := by simpa [gg] using hm
    rcases Contraction.mem_cut.mp he with h'|h'
    · exact h'.2 (hmem.mp h'.1)
    · exact h'.2 (hmem.mpr h'.1)
  have leaf (i : Leaf p q) : attach i ∈ S.toLeft ↔ Sum.inr i ∈ S := by
    simpa [gg] using sameEnd (Sum.inr i)
  rcases hbase with he|he
  · have ht : S = ∅ := by
      ext i
      cases i with
      | inl v => rw [← mem_toLeft,he]; simp
      | inr i => rw [← leaf,he]; simp
    exact hs.ne_empty ht
  · apply hun
    apply eq_univ_of_forall
    intro i
    cases i with
    | inl v => rw [← mem_toLeft,he]; simp
    | inr i => rw [← leaf,he]; simp

/-- All edge-multisets, not merely forests, have score at least four. -/
theorem multiset_lower (m : EE p q → ℕ) (h : Matching.Parity (gg p q) (TT p q) m) :
    4 ≤ Quota.energy (gg p q) (LL p q) (UU p q) (fun _ => 1) quota (counts m) := by
  have hc := Quota.cancel_energy_le (gg p q) (LL p q) (UU p q) (fun _ => 1) quota
    lengths_nonneg (fun _ _ => zero_le_one) m
  rw [integral_score _ (Matching.cancel_join h)] at hc
  exact hc

/-- Every pair of positive allowances with a strict increase towards
the larger region has a connected, loopless, free-interior witness.
The fractional cost is three and every integral multiset join costs
at least four. -/
theorem arbitrary_drop (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    let p := a-1
    let q := b-a-1
    quota (AA p q) = 2*(a:ℚ) ∧ quota (CC p q) = 2*(b:ℚ) ∧
    EJ.Feas (gg p q) (TT p q) (z p q) ∧
    Quota.energy (gg p q) (LL p q) (UU p q) (fun _ => 1) quota (z p q) = 3 ∧
    ∀ m : EE p q → ℕ, Matching.Parity (gg p q) (TT p q) m →
      4 ≤ Quota.energy (gg p q) (LL p q) (UU p q) (fun _ => 1) quota (counts m) := by
  dsimp only
  refine ⟨?_,?_,z_feasible,fractional_score,multiset_lower⟩
  · simp [quota,Nat.cast_sub ha]
  · have hba : a ≤ b := by omega
    have hba' : 1 ≤ b-a := by omega
    simp [quota,Ne.symm (@AA_ne_CC (a-1) (b-a-1)),Nat.cast_sub ha,Nat.cast_sub hba,Nat.cast_sub hba']
    ring

/-- Exact general counterexample with all geometric and cost hypotheses
in one theorem. The extra leaves number 2(a-1) at u and 2(b-a-1) at v;
the two original leaves at u complete the manuscript's 2a leaves. -/
theorem arbitrary_drop_full (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    let p := a-1
    let q := b-a-1
    Connected (gg p q) ∧ (∀ e, (gg p q).a e ≠ (gg p q).b e) ∧
    Even (TT p q).card ∧ (∀ e, 0 ≤ LL p q e) ∧
    AA p q ⊂ CC p q ∧
    (∀ S ∈ UU p q, S.Nonempty ∧ Disjoint (TT p q) S) ∧
    (∀ S ∈ UU p q, ∀ R ∈ UU p q, S ⊆ R ∨ R ⊆ S ∨ Disjoint S R) ∧
    Contraction.FreeInterior (gg p q) (UU p q) (LL p q) ∧
    quota (AA p q) = 2*(a:ℚ) ∧ quota (CC p q) = 2*(b:ℚ) ∧
    EJ.Feas (gg p q) (TT p q) (z p q) ∧
    Quota.energy (gg p q) (LL p q) (UU p q) (fun _ => 1) quota (z p q) = 3 ∧
    ∀ m : EE p q → ℕ, Matching.Parity (gg p q) (TT p q) m →
      4 ≤ Quota.energy (gg p q) (LL p q) (UU p q) (fun _ => 1) quota (counts m) := by
  dsimp only
  exact ⟨connected,graph_data.1,graph_data.2,lengths_nonneg,geometry.1,geometry.2.1,
    geometry.2.2.1,geometry.2.2.2,arbitrary_drop a b ha hab⟩

#print axioms arbitrary_drop_full

#print axioms arbitrary_drop
#print axioms geometry
#print axioms connected

#print axioms fractional_score
#print axioms integral_score
end PCTSP.QuotaCounterexampleGeneral
