module

public import PCTSP.Quota
public import PCTSP.CutParity
public import PCTSP.Lift
public import PCTSP.EJBasic
public import PCTSP.Closure
public import PCTSP.Trails

@[expose] public section

namespace PCTSP.Quota
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Cancelling all pairs of copies preserves parity and does not increase
the discounted objective for arbitrary thresholds and nonnegative tolls.
In particular the edge-set and multiset formulations have the same
minimum whenever a minimum edge-set join exists. -/
theorem cancel_energy_le (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (w q : Finset V → ℚ) (hl : ∀ e, 0 ≤ l e)
    (hw : ∀ C ∈ U, 0 ≤ w C) (m : E → ℕ) :
    energy g l U w q (ind (Matching.cancel m)) ≤ energy g l U w q (counts m) := by
  have coord (e : E) : ind (Matching.cancel m) e ≤ counts m e := by
    by_cases h : e ∈ Matching.cancel m
    · have h' := (mem_filter.mp h).2
      have hp : 1 ≤ m e := by omega
      simpa [ind,counts,h] using (show (1:ℚ) ≤ (m e : ℚ) by exact_mod_cast hp)
    · simp [ind,counts,h]
  unfold energy
  apply add_le_add (Matching.cancel_le hl m)
  apply sum_le_sum
  intro C hc
  apply mul_le_mul_of_nonneg_left _ (hw C hc)
  apply max_le_max _ le_rfl
  apply sub_le_sub_right
  exact sum_le_sum fun e _ => coord e

end PCTSP.Quota

/-!
The wrong-monotonicity example in Appendix C, instantiated by h_A = 1
and h_C = 2. A={u} is strictly inside C={u,v}. The six terminals are
a,b,c,d,p,q, with p and q zero-cost leaves at u. The remaining zero-cost
edges are au,bu,cv,dv,uv, and the two paid edges ac,bd cost two each.
Every integral join costs four under the quota objective, whereas the
average of two joins is fractional-feasible and costs three.
-/
namespace PCTSP.QuotaCounterexample
open Finset Model

abbrev V := Fin 8
abbrev E := Fin 9

/-- Edges: au, bu, cv, dv, uv, ac, bd, up, uq (in this order).
Vertices: a,b,c,d,u,v,p,q. -/
def endpoints (e : E) : V × V :=
  match e.val with
  | 0 => (0,4)
  | 1 => (1,4)
  | 2 => (2,5)
  | 3 => (3,5)
  | 4 => (4,5)
  | 5 => (0,2)
  | 6 => (1,3)
  | 7 => (4,6)
  | _ => (4,7)

def g : Graph V E := ⟨fun e => (endpoints e).1, fun e => (endpoints e).2⟩
def T : Finset V := {0,1,2,3,6,7}
def A : Finset V := {4}
def C : Finset V := {4,5}
def U : Finset (Finset V) := {A,C}
def l (e : E) : ℚ := (if e = 5 then 2 else 0) + (if e = 6 then 2 else 0)

def quotaEnergy (z : E → ℚ) : ℚ :=
  cost l z + max (mass z (g.cut A) - 2) 0 +
    max (mass z (g.cut C) - 4) 0

def J0 : Finset E := {0,1,2,3,7,8}
def J2 : Finset E := {5,6,7,8}
def fractional : E → ℚ := Interpolation.mix (ind J0) (ind J2) (1/2)

/-- The edge lengths are nonnegative, the two nonempty regions are
laminar and disjoint from T, with free interiors. -/
theorem geometry :
    (∀ e, 0 ≤ l e) ∧ A ⊂ C ∧
    (∀ X ∈ U, X.Nonempty ∧ Disjoint T X) ∧
    (∀ X ∈ U, ∀ Y ∈ U, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y) ∧
    Contraction.FreeInterior g U l := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro e
    unfold l
    split <;> split <;> norm_num
  · intro X hX
    simp only [U,mem_insert,mem_singleton] at hX
    rcases hX with rfl|rfl <;> decide
  · intro X hX Y hY
    simp only [U,mem_insert,mem_singleton] at hX hY
    rcases hX with rfl|rfl <;> rcases hY with rfl|rfl <;> decide
  -- With a singleton region there is no nonempty proper subset;
  -- with {u,v}, its sole internal edge uv has length zero.
  · intro X hX S hs hn
    simp only [U,mem_insert,mem_singleton] at hX
    rcases hX with rfl|rfl
    · exact (hn.ne_empty (eq_empty_of_ssubset_singleton hs)).elim
    · obtain ⟨x,hx⟩ := hn
      obtain ⟨y,hy,hny⟩ := exists_of_ssubset hs
      have hxC := (Finset.ssubset_iff_subset_ne.mp hs).1 hx
      simp only [C,mem_insert,mem_singleton] at hxC hy
      have cross : (4 : E) ∈ g.cut S := by
        apply Contraction.mem_cut.mpr
        change ((4:V) ∈ S ∧ (5:V) ∉ S) ∨ (5:V) ∈ S ∧ (4:V) ∉ S
        rcases hxC with rfl|rfl <;> rcases hy with rfl|rfl
        · exact (hny hx).elim
        · exact Or.inl ⟨hx,hny⟩
        · exact Or.inr ⟨hx,hny⟩
        · exact (hny hx).elim
      exact ⟨4,cross,by decide,by decide,by simp [l,show (4:E) ≠ 5 by decide,show (4:E) ≠ 6 by decide]⟩

/-- The example is a connected, loopless graph with an even terminal set. -/
theorem connected : Connected g := by
  intro S hs hun
  by_contra hn
  have sameEnd (e : E) : g.a e ∈ S ↔ g.b e ∈ S := by
    by_cases ha : g.a e ∈ S <;> by_cases hb : g.b e ∈ S
    · simp [ha,hb]
    · exact (hn ⟨e,Contraction.mem_cut.mpr (Or.inl ⟨ha,hb⟩)⟩).elim
    · exact (hn ⟨e,Contraction.mem_cut.mpr (Or.inr ⟨hb,ha⟩)⟩).elim
    · simp [ha,hb]
  have e0 := sameEnd 0
  have e1 := sameEnd 1
  have e2 := sameEnd 2
  have e3 := sameEnd 3
  have e4 := sameEnd 4
  have e7 := sameEnd 7
  have e8 := sameEnd 8
  change (0:V) ∈ S ↔ (4:V) ∈ S at e0
  change (1:V) ∈ S ↔ (4:V) ∈ S at e1
  change (2:V) ∈ S ↔ (5:V) ∈ S at e2
  change (3:V) ∈ S ↔ (5:V) ∈ S at e3
  change (4:V) ∈ S ↔ (5:V) ∈ S at e4
  change (4:V) ∈ S ↔ (6:V) ∈ S at e7
  change (4:V) ∈ S ↔ (7:V) ∈ S at e8
  have classify : ∀ v : V, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨
      v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by decide
  have hsame (v : V) : v ∈ S ↔ (4:V) ∈ S := by
    rcases classify v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2.trans e4.symm
    · exact e3.trans e4.symm
    · rfl
    · exact e4.symm
    · exact e7.symm
    · exact e8.symm
  obtain ⟨v,hv⟩ := hs
  have hu := (hsame v).mp hv
  exact hun (eq_univ_of_forall fun w => (hsame w).mpr hu)

theorem graph_data : (∀ e : E, g.a e ≠ g.b e) ∧ Even T.card := by
  decide

private theorem join_both : Join g T J0 ∧ Join g T J2 := by
  have h : ∀ v : V, Contraction.n g J0 {v} % 2 = (T ∩ {v}).card % 2 ∧
      Contraction.n g J2 {v} % 2 = (T ∩ {v}).card % 2 := by decide
  exact ⟨Contraction.of_singletons (fun v => (h v).1),
    Contraction.of_singletons (fun v => (h v).2)⟩

theorem fractional_feasible : Interpolation.admissible g T fractional := by
  exact Interpolation.admissible_mix (Interpolation.admissible_ind join_both.1)
    (Interpolation.admissible_ind join_both.2) (by norm_num) (by norm_num)

private def bit (J : Finset E) (e : E) : ℕ := if e ∈ J then 1 else 0

private theorem bit_le_one (J : Finset E) (e : E) : bit J e ≤ 1 := by
  unfold bit
  split <;> omega

private theorem count_bits (J H : Finset E) :
    (J ∩ H).card = ∑ e ∈ H, bit J e := by
  simp [bit,Finset.sum_boole,inter_comm]

private theorem cut0 : g.cut ({0} : Finset V) = {0,5} := by decide
private theorem cut1 : g.cut ({1} : Finset V) = {1,6} := by decide
private theorem cut2 : g.cut ({2} : Finset V) = {2,5} := by decide
private theorem cut3 : g.cut ({3} : Finset V) = {3,6} := by decide
private theorem cut4 : g.cut ({4} : Finset V) = {0,1,4,7,8} := by decide
private theorem cut6 : g.cut ({6} : Finset V) = {7} := by decide
private theorem cut7 : g.cut ({7} : Finset V) = {8} := by decide
private theorem cutA : g.cut A = {0,1,4,7,8} := cut4
private theorem cutC : g.cut C = {0,1,2,3,7,8} := by decide

private theorem singles (J : Finset E) (h : Join g T J) :
    bit J 0 + bit J 5 = 1 ∧ bit J 1 + bit J 6 = 1 ∧
    bit J 2 + bit J 5 = 1 ∧ bit J 3 + bit J 6 = 1 ∧
    bit J 7 = 1 ∧ bit J 8 = 1 ∧
    (bit J 0 + bit J 1 + bit J 4 + bit J 7 + bit J 8) % 2 = 0 := by
  have h0 := h {0}
  have h1 := h {1}
  have h2 := h {2}
  have h3 := h {3}
  have h4 := h {4}
  have h6 := h {6}
  have h7 := h {7}
  rw [cut0,count_bits,show (T ∩ {0}).card % 2 = 1 by decide] at h0
  rw [cut1,count_bits,show (T ∩ {1}).card % 2 = 1 by decide] at h1
  rw [cut2,count_bits,show (T ∩ {2}).card % 2 = 1 by decide] at h2
  rw [cut3,count_bits,show (T ∩ {3}).card % 2 = 1 by decide] at h3
  rw [cut4,count_bits,show (T ∩ {4}).card % 2 = 0 by decide] at h4
  rw [cut6,count_bits,show (T ∩ {6}).card % 2 = 1 by decide] at h6
  rw [cut7,count_bits,show (T ∩ {7}).card % 2 = 1 by decide] at h7
  rw [sum_insert (by decide : (0:E) ∉ ({5}:Finset E)),sum_singleton] at h0
  rw [sum_insert (by decide : (1:E) ∉ ({6}:Finset E)),sum_singleton] at h1
  rw [sum_insert (by decide : (2:E) ∉ ({5}:Finset E)),sum_singleton] at h2
  rw [sum_insert (by decide : (3:E) ∉ ({6}:Finset E)),sum_singleton] at h3
  rw [sum_insert (by decide : (0:E) ∉ ({1,4,7,8}:Finset E)),
    sum_insert (by decide : (1:E) ∉ ({4,7,8}:Finset E)),
    sum_insert (by decide : (4:E) ∉ ({7,8}:Finset E)),
    sum_insert (by decide : (7:E) ∉ ({8}:Finset E)),sum_singleton] at h4
  rw [sum_singleton] at h6 h7
  have b0 := bit_le_one J 0
  have b1 := bit_le_one J 1
  have b2 := bit_le_one J 2
  have b3 := bit_le_one J 3
  have b4 := bit_le_one J 4
  have b5 := bit_le_one J 5
  have b6 := bit_le_one J 6
  have b7 := bit_le_one J 7
  have b8 := bit_le_one J 8
  omega

private theorem cost_formula (J : Finset E) :
    cost l (ind J) = 2 * ((bit J 5 : ℚ) + bit J 6) := by
  by_cases h5 : (5:E) ∈ J <;> by_cases h6 : (6:E) ∈ J <;>
    simp [cost,l,ind,bit,add_mul,sum_add_distrib,ite_mul,h5,h6]
  norm_num

private theorem mass_A (J : Finset E) :
    mass (ind J) (g.cut A) =
      (bit J 0 : ℚ) + bit J 1 + bit J 4 + bit J 7 + bit J 8 := by
  rw [mass_ind,cutA,count_bits,
    sum_insert (by decide : (0:E) ∉ ({1,4,7,8}:Finset E)),
    sum_insert (by decide : (1:E) ∉ ({4,7,8}:Finset E)),
    sum_insert (by decide : (4:E) ∉ ({7,8}:Finset E)),
    sum_insert (by decide : (7:E) ∉ ({8}:Finset E)),sum_singleton]
  push_cast
  ring

private theorem mass_C (J : Finset E) :
    mass (ind J) (g.cut C) =
      (bit J 0 : ℚ) + bit J 1 + bit J 2 + bit J 3 + bit J 7 + bit J 8 := by
  rw [mass_ind,cutC,count_bits,
    sum_insert (by decide : (0:E) ∉ ({1,2,3,7,8}:Finset E)),
    sum_insert (by decide : (1:E) ∉ ({2,3,7,8}:Finset E)),
    sum_insert (by decide : (2:E) ∉ ({3,7,8}:Finset E)),
    sum_insert (by decide : (3:E) ∉ ({7,8}:Finset E)),
    sum_insert (by decide : (7:E) ∉ ({8}:Finset E)),sum_singleton]
  push_cast
  ring

/-- Every edge-set join pays exactly four. Parity determines all the
unpaid edges from the choice of the two paid edges. -/
theorem integral_value (J : Finset E) (h : Join g T J) :
    quotaEnergy (ind J) = 4 := by
  obtain ⟨h0,h1,h2,h3,h7,h8,h4⟩ := singles J h
  have b4 := bit_le_one J 4
  have b5 := bit_le_one J 5
  have b6 := bit_le_one J 6
  have cases : bit J 5 + bit J 6 = 0 ∨ bit J 5 + bit J 6 = 1 ∨
      bit J 5 + bit J 6 = 2 := by omega
  unfold quotaEnergy
  rw [cost_formula,mass_A,mass_C]
  rcases cases with hc | hc | hc
  · have t0 : bit J 5 + bit J 6 = 0 := hc
    have t1 : bit J 0 + bit J 1 + bit J 4 + bit J 7 + bit J 8 = 4 := by omega
    have t2 : bit J 0 + bit J 1 + bit J 2 + bit J 3 + bit J 7 + bit J 8 = 6 := by omega
    have a0 : (bit J 5 : ℚ) + bit J 6 = 0 := by exact_mod_cast t0
    have a1 : (bit J 0 : ℚ) + bit J 1 + bit J 4 + bit J 7 + bit J 8 = 4 := by exact_mod_cast t1
    have a2 : (bit J 0 : ℚ) + bit J 1 + bit J 2 + bit J 3 + bit J 7 + bit J 8 = 6 := by exact_mod_cast t2
    rw [a0,a1,a2]
    norm_num
  · have t1 : bit J 0 + bit J 1 + bit J 4 + bit J 7 + bit J 8 = 4 := by omega
    have t2 : bit J 0 + bit J 1 + bit J 2 + bit J 3 + bit J 7 + bit J 8 = 4 := by omega
    have a0 : (bit J 5 : ℚ) + bit J 6 = 1 := by exact_mod_cast hc
    have a1 : (bit J 0 : ℚ) + bit J 1 + bit J 4 + bit J 7 + bit J 8 = 4 := by exact_mod_cast t1
    have a2 : (bit J 0 : ℚ) + bit J 1 + bit J 2 + bit J 3 + bit J 7 + bit J 8 = 4 := by exact_mod_cast t2
    rw [a0,a1,a2]
    norm_num
  · have t1 : bit J 0 + bit J 1 + bit J 4 + bit J 7 + bit J 8 = 2 := by omega
    have t2 : bit J 0 + bit J 1 + bit J 2 + bit J 3 + bit J 7 + bit J 8 = 2 := by omega
    have a0 : (bit J 5 : ℚ) + bit J 6 = 2 := by exact_mod_cast hc
    have a1 : (bit J 0 : ℚ) + bit J 1 + bit J 4 + bit J 7 + bit J 8 = 2 := by exact_mod_cast t1
    have a2 : (bit J 0 : ℚ) + bit J 1 + bit J 2 + bit J 3 + bit J 7 + bit J 8 = 2 := by exact_mod_cast t2
    rw [a0,a1,a2]
    norm_num

theorem fractional_value : quotaEnergy fractional = 3 := by
  unfold quotaEnergy fractional
  rw [Interpolation.cost_mix,Interpolation.mass_mix,Interpolation.mass_mix]
  have lc0 : cost l (ind J0) = 0 := by
    rw [cost_formula,show bit J0 5 = 0 by decide,show bit J0 6 = 0 by decide]
    norm_num
  have lc2 : cost l (ind J2) = 4 := by
    rw [cost_formula,show bit J2 5 = 1 by decide,show bit J2 6 = 1 by decide]
    norm_num
  rw [lc0,lc2,
    show mass (ind J0) (g.cut A) = 4 by
      rw [mass_ind,show (J0 ∩ g.cut A).card = 4 by decide]; norm_num,
    show mass (ind J2) (g.cut A) = 2 by
      rw [mass_ind,show (J2 ∩ g.cut A).card = 2 by decide]; norm_num,
    show mass (ind J0) (g.cut C) = 6 by
      rw [mass_ind,show (J0 ∩ g.cut C).card = 6 by decide]; norm_num,
    show mass (ind J2) (g.cut C) = 2 by
      rw [mass_ind,show (J2 ∩ g.cut C).card = 2 by decide]; norm_num]
  norm_num

/-- Violating nested-allowance monotonicity by one already destroys
the rational rounding conclusion, despite free interiors. -/
theorem no_rounding :
    EJ.Feas g T fractional ∧ quotaEnergy fractional = 3 ∧
      ∀ J : Finset E, Join g T J → 4 = quotaEnergy (ind J) :=
  ⟨⟨fun e => (fractional_feasible.1 e).1,fractional_feasible.2⟩,
    fractional_value,fun J h => (integral_value J h).symm⟩

/-- Two allowed crossings at A and four at its strict superset C. -/
def allowance (X : Finset V) : ℕ := if X = A then 1 else 2

def threshold (X : Finset V) : ℚ := 2 * (allowance X : ℚ)

theorem allowance_data : allowance A = 1 ∧ allowance C = 2 ∧
    ∀ X ∈ U, 1 ≤ allowance X := by
  refine ⟨by decide,by decide,?_⟩
  intro X hx
  unfold allowance
  split <;> omega

theorem quotaEnergy_eq (z : E → ℚ) :
    Quota.energy g l U (fun _ => 1) threshold z = quotaEnergy z := by
  unfold Quota.energy U quotaEnergy
  rw [sum_insert (by decide : A ∉ ({C}:Finset (Finset V))),sum_singleton]
  simp [threshold,allowance,show C ≠ A by decide]
  ring

/-- In precisely the variable-threshold formulation, the fractional point
cannot be rounded without increasing its cost. -/
theorem disproves_unrestricted_quota_rounding :
    ¬ ∃ J : Finset E, Join g T J ∧
      Quota.energy g l U (fun _ => 1) threshold (ind J) ≤
        Quota.energy g l U (fun _ => 1) threshold fractional := by
  rintro ⟨J,hj,hc⟩
  rw [quotaEnergy_eq,quotaEnergy_eq,integral_value J hj,fractional_value] at hc
  norm_num at hc


/-- The example rules out all multiset joins too, not just edge sets. -/
theorem multiset_lower (m : E → ℕ) (hm : Matching.Parity g T m) :
    4 ≤ Quota.energy g l U (fun _ => 1) threshold (counts m) := by
  have hc := Quota.cancel_energy_le g l U (fun _ => 1) threshold
    geometry.1 (fun _ _ => zero_le_one) m
  rw [quotaEnergy_eq,integral_value _ (Matching.cancel_join hm)] at hc
  exact hc

theorem disproves_multiset_quota_rounding :
    ¬ ∃ m : E → ℕ, Matching.Parity g T m ∧
      Quota.energy g l U (fun _ => 1) threshold (counts m) ≤
        Quota.energy g l U (fun _ => 1) threshold fractional := by
  rintro ⟨m,hm,hc⟩
  have he := multiset_lower m hm
  rw [quotaEnergy_eq fractional,fractional_value] at hc
  linarith

end PCTSP.QuotaCounterexample
