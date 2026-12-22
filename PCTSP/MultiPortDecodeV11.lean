module

public import PCTSP.MultiPortProject
public import PCTSP.CompactDirectionV7

@[expose] public section

/-! Any capped-star join that dominates the marked fractional vector
decodes by a direct parity scan. No additional optimization or pruning
oracle is required. -/
namespace PCTSP.MultiPortV6
open Finset Model
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {g : Graph V E} {p : V → ℕ} {R T : Finset V} {x c : E → ℚ}
set_option linter.unusedSectionVars false

def multiplicity (g : Graph V E) (p : V → ℕ) (I : Finset (Edge g p)) (e : E) : ℕ :=
  ∑ i : Fin (p (g.a e)), ∑ j : Fin (p (g.b e)), if Sum.inl ⟨e,(i,j)⟩ ∈ I then 1 else 0
def projectParity (g : Graph V E) (p : V → ℕ) (I : Finset (Edge g p)) : Finset E :=
  univ.filter (fun e => multiplicity g p I e % 2 = 1)
def markedCost (g : Graph V E) (p : V → ℕ) (R : Finset V) (x c : E → ℚ) : Edge g p → ℚ :=
  Twins.marked (graph g p R) (leaves p R)
    (cost (base g p c) (split g p R x) + 1) (base g p c)

lemma project_ind_nat (I : Finset (Edge g p)) (e : E) :
    project g p (ind I) e = (multiplicity g p I e : ℚ) := by
  simp [project,multiplicity,ind]

lemma projectParity_ind (I : Finset (Edge g p)) (e : E) :
    ind (projectParity g p I) e = (multiplicity g p I e % 2 : ℕ) := by
  have h := Nat.mod_lt (multiplicity g p I e) (by decide : 2 > 0)
  by_cases hh : multiplicity g p I e % 2 = 1
  · simp [projectParity,ind,hh]
  · have hh' : multiplicity g p I e % 2 = 0 := by omega
    simp [projectParity,ind,hh']

lemma parity_le (I : Finset (Edge g p)) (e : E) :
    ind (projectParity g p I) e ≤ project g p (ind I) e := by
  rw [projectParity_ind,project_ind_nat]
  exact_mod_cast Nat.mod_le (multiplicity g p I e) 2

lemma parity_card (I : Finset (Edge g p)) (D : Finset E) :
    ((projectParity g p I) ∩ D).card % 2 = (∑ e ∈ D, multiplicity g p I e) % 2 := by
  have h1 : (((projectParity g p I) ∩ D).card : ℚ) =
      ∑ e ∈ D, (multiplicity g p I e % 2 : ℕ) := by
    rw [← mass_ind, Nat.cast_sum]
    unfold mass
    exact sum_congr rfl fun e _ => projectParity_ind I e
  have h2 : ((projectParity g p I) ∩ D).card = ∑ e ∈ D, multiplicity g p I e % 2 := by
    exact_mod_cast h1
  rw [h2]
  clear h1 h2
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,Nat.add_mod,Nat.add_mod (multiplicity g p I a),Nat.mod_mod,← ih]

theorem projectParity_join (hp : ∀ v, 0 < p v) (hd : Disjoint T R)
    (hev : ∀ v ∈ R, Even (p v))
    {I : Finset (Edge g p)} (hi : Join (graph g p R) (terms p T R) I) :
    Join g T (projectParity g p I) := by
  intro S
  rw [parity_card]
  have hcount : (∑ e ∈ g.cut S, multiplicity g p I e) =
      (I ∩ (graph g p R).cut (both p S)).card := by
    have h : (∑ e ∈ g.cut S, (multiplicity g p I e : ℚ)) =
        ((I ∩ (graph g p R).cut (both p S)).card : ℚ) := by
      simp only [← project_ind_nat]
      change mass (project g p (ind I)) (g.cut S) = _
      rw [star_project_mass,mass_ind]
    exact_mod_cast h
  rw [hcount,hi]
  have h := odd_both hp hd hev S
  unfold oddCut at h
  simp only [Nat.odd_iff] at h
  have h1 := Nat.mod_lt ((terms p T R ∩ both p S).card) (by decide : 2 > 0)
  have h2 := Nat.mod_lt ((T ∩ S).card) (by decide : 2 > 0)
  omega

theorem markedCost_nonneg (hp : ∀ v, 0 < p v) (hx : EJ.Feas g T x)
    (hb : ∀ v ∈ R, mass x (g.cut {v}) ≤ p v) (hc : ∀ e, 0 ≤ c e) :
    ∀ e, 0 ≤ markedCost g p R x c e := by
  have hn := split_nonneg hp hx.1 hb
  have hbase : ∀ e, 0 ≤ base g p c e := by rintro (a|a); exact hc _; exact le_rfl
  have hsum : 0 ≤ cost (base g p c) (split g p R x) :=
    sum_nonneg fun e _ => mul_nonneg (hbase e) (hn e)
  intro e
  unfold markedCost Twins.marked
  refine add_nonneg (hbase e) (sum_nonneg fun v _ => ?_)
  split
  · linarith
  · exact le_rfl

theorem capped_from_join (hp : ∀ v, 0 < p v) (hev : ∀ v ∈ R, Even (p v))
    (hx : EJ.Feas g T x) (hb : ∀ v ∈ R, mass x (g.cut {v}) ≤ p v)
    (hd : Disjoint T R) (hc : ∀ e, 0 ≤ c e)
    {I : Finset (Edge g p)}
    (hi : Join (graph g p R) (terms p T R) I)
    (hcost : cost (markedCost g p R x c) (ind I) ≤
      cost (markedCost g p R x c) (split g p R x)) :
    Join g T (projectParity g p I) ∧ cost c (ind (projectParity g p I)) ≤ cost c x ∧
      ∀ v ∈ R, (projectParity g p I ∩ g.cut {v}).card ≤ p v := by
  obtain ⟨hcheap,hw⟩ := Twins.toll_from_join (feasible hp hx hb hd hev) (R := leaves p R)
    (by rintro ⟨v,o⟩ hv; cases o with
        | none => exact False.elim (center_not_leaf v hv)
        | some i => exact one (g:=g) (x:=x) hp v ((leaf_mem v i).mp hv) i)
    (show leaves p R ⊆ terms p T R from subset_union_right)
    (show ∀ e, 0 ≤ base g p c e by rintro (a|a); exact hc _; exact le_rfl)
    hi hcost
  refine ⟨projectParity_join hp hd hev hi,?_,?_⟩
  · apply le_trans _ (hcheap.trans (star_cost_split hp hx.1 hc))
    rw [← star_project_cost]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (parity_le I e) (hc e)
  intro v hv
  have hq : mass (ind (projectParity g p I)) (g.cut {v}) ≤ p v := by
    apply le_trans (sum_le_sum (s := g.cut {v}) (fun e _ => parity_le I e))
    change mass (project g p (ind I)) (g.cut {v}) ≤ _
    rw [star_project_mass]
    apply le_trans (star_degree _ (by intro e; unfold ind; split <;> norm_num) _ hv)
    have hh (i : Fin (p v)) : mass (ind I) ((graph g p R).cut {leaf p v i}) = 1 :=
      hw _ ((leaf_mem v i).mpr hv)
    simp [hh]
  rw [mass_ind] at hq
  exact_mod_cast hq

#print axioms projectParity_join
#print axioms capped_from_join
end PCTSP.MultiPortV6
