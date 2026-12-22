module

public import PCTSP.MultiPortV6

@[expose] public section

/-! Project a star-gadget join to the original graph without increasing
cost or violating any prescribed degree caps. Repeated original labels
are harmless: odd-cut coverage suffices to prune the support to a join. -/
namespace PCTSP.MultiPortV6
open Finset Model
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {g : Graph V E} {p : V → ℕ} {R T : Finset V} {x c : E → ℚ}

omit [DecidableEq V] [DecidableEq E] in
lemma star_project_cost (y : Edge g p → ℚ) :
    cost c (project g p y) = cost (base g p c) y := by
  simp [project,cost,base,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,mul_sum]

omit [Fintype V] [DecidableEq E] in
lemma project_split (hp : ∀ v, 0 < p v) (e : E) :
    project g p (split g p R x) e = if g.a e = g.b e then 0 else x e := by
  unfold project
  simp only [split,Sum.elim_inl]
  split
  · simp
  · have h1 : (p (g.a e) : ℚ) ≠ 0 := by exact_mod_cast (hp (g.a e)).ne'
    have h2 : (p (g.b e) : ℚ) ≠ 0 := by exact_mod_cast (hp (g.b e)).ne'
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp <;> ring

omit [DecidableEq E] in
lemma star_cost_split (hp : ∀ v, 0 < p v) (hx : ∀ e, 0 ≤ x e) (hc : ∀ e, 0 ≤ c e) :
    cost (base g p c) (split g p R x) ≤ cost c x := by
  rw [← star_project_cost]
  apply sum_le_sum
  intro e _
  refine mul_le_mul_of_nonneg_left ?_ (hc e)
  rw [project_split hp]
  split <;> first | exact hx _ | exact le_rfl

omit [DecidableEq E] in
lemma star_project_mass (A : Finset V) (y : Edge g p → ℚ) :
    mass (project g p y) (g.cut A) = mass y ((graph g p R).cut (both p A)) := by
  simp [mass,Graph.cut,project,graph,both_mem,port_fst,leaf,center,sum_filter,
    Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  split <;> simp

omit [Fintype V] [Fintype E] in
lemma star_integral_project (J : Finset (Edge g p)) (e : E) :
    project g p (ind J) e = 0 ∨ 1 ≤ project g p (ind J) e := by
  have hn (t : Edge g p) : 0 ≤ ind J t := by unfold ind; split <;> norm_num
  by_cases h : ∃ (i : Fin (p (g.a e))) (j : Fin (p (g.b e))), (Sum.inl ⟨e,(i,j)⟩ : Edge g p) ∈ J
  · right
    obtain ⟨i,j,hij⟩ := h
    have hh : ind J (.inl ⟨e,(i,j)⟩) = 1 := ite_eq_left hij
    unfold project
    calc (1 : ℚ) = ind J (.inl ⟨e,(i,j)⟩) := hh.symm
      _ ≤ ∑ j' : Fin (p (g.b e)), ind J (.inl ⟨e,(i,j')⟩) :=
        single_le_sum (f := fun j' : Fin (p (g.b e)) => ind J (.inl ⟨e,(i,j')⟩))
          (fun j' _ => hn _) (mem_univ j)
      _ ≤ ∑ i' : Fin (p (g.a e)), ∑ j' : Fin (p (g.b e)), ind J (.inl ⟨e,(i',j')⟩) :=
        single_le_sum (f := fun i' : Fin (p (g.a e)) => ∑ j' : Fin (p (g.b e)), ind J (.inl ⟨e,(i',j')⟩))
          (fun i' _ => sum_nonneg fun j' _ => hn _) (mem_univ i)
  · left
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right (fun hij => h ⟨i,j,hij⟩)

omit [DecidableEq E] in
/-- Every edge that exits a capped group is incident to one of its leaves. -/
lemma outgoing_leaf {v : V} (hv : v ∈ R) {e : Edge g p}
    (he : e ∈ (graph g p R).cut (both p {v})) :
    ∃ i : Fin (p v), e ∈ (graph g p R).cut {leaf p v i} := by
  rcases e with (⟨e,i,j⟩|⟨w,i⟩)
  · have ha : g.a e = v ∧ g.b e ≠ v ∨ g.b e = v ∧ g.a e ≠ v := by
      simpa [Graph.cut,graph,both_mem,port_fst] using he
    rcases ha with ⟨ha,hb⟩|⟨hb,ha⟩
    · subst v
      refine ⟨i,?_⟩
      have hp1 : port p R (g.a e) i = leaf p (g.a e) i := by
        simp [port,hv]
      have hp2 : port p R (g.b e) j ≠ leaf p (g.a e) i := by
        intro h
        exact hb (by simpa [port_fst,leaf] using congrArg Sigma.fst h)
      simp [Graph.cut,graph,hp1,hp2]
    · subst v
      refine ⟨j,?_⟩
      have hp1 : port p R (g.b e) j = leaf p (g.b e) j := by
        simp [port,hv]
      have hp2 : port p R (g.a e) i ≠ leaf p (g.b e) j := by
        intro h
        exact ha (by simpa [port_fst,leaf] using congrArg Sigma.fst h)
      simp [Graph.cut,graph,hp1,hp2]
  · simp [Graph.cut,graph,both_mem,leaf,center] at he

omit [DecidableEq E] in
/-- The cut of the full group has at most its leaves' total degree. -/
lemma star_degree (y : Edge g p → ℚ) (hy : ∀ e, 0 ≤ y e) (v : V) (hv : v ∈ R) :
    mass y ((graph g p R).cut (both p {v})) ≤
      ∑ i : Fin (p v), mass y ((graph g p R).cut {leaf p v i}) := by
  classical
  have hh (A : Finset (Edge g p)) : mass y A = ∑ e, if e ∈ A then y e else 0 := by
    simp [mass,← sum_filter]
  simp_rw [hh]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  split
  · rename_i he
    obtain ⟨i,hi⟩ := outgoing_leaf hv he
    calc y e = (if e ∈ (graph g p R).cut {leaf p v i} then y e else 0) := (ite_eq_left hi).symm
      _ ≤ ∑ j : Fin (p v), if e ∈ (graph g p R).cut {leaf p v j} then y e else 0 :=
        single_le_sum (f := fun j : Fin (p v) => if e ∈ (graph g p R).cut {leaf p v j} then y e else 0)
          (fun j _ => by split_ifs <;> first | exact hy _ | exact le_rfl) (mem_univ i)
  · exact sum_nonneg fun i _ => by split <;> first | exact hy _ | exact le_rfl

/-- Simultaneous caps, conditional only on the gadget's fractional
feasibility and unit degree at each artificial terminal. -/
theorem capped_of_split (hp : ∀ v, 0 < p v) (hev : ∀ v ∈ R, Even (p v))
    (hx : ∀ e, 0 ≤ x e) (hd : Disjoint T R) (hc : ∀ e, 0 ≤ c e)
    (hfeas : EJ.Feas (graph g p R) (terms p T R) (split g p R x))
    (hunit : ∀ v ∈ R, ∀ i : Fin (p v),
      mass (split g p R x) ((graph g p R).cut {leaf p v i}) = 1) :
    ∃ J, Join g T J ∧ cost c (ind J) ≤ cost c x ∧
      ∀ v ∈ R, (J ∩ g.cut {v}).card ≤ p v := by
  obtain ⟨J,hj,hcost,hw⟩ := Twins.toll hfeas (R := leaves p R)
    (by rintro ⟨v,o⟩ hv; cases o with
        | none => exact False.elim (center_not_leaf v hv)
        | some i => exact hunit v ((leaf_mem v i).mp hv) i)
    (show leaves p R ⊆ terms p T R from subset_union_right)
    (show ∀ e, 0 ≤ base g p c e by rintro (a|a); exact hc _; exact le_rfl)
  let q := project g p (ind J)
  let A := univ.filter (fun e => q e ≠ 0)
  have hcover : EJ.Covers g T A := by
    intro S ho
    have hh := (odd_both hp hd hev S).mpr ho
    have hpar := hj (both p S)
    unfold oddCut at hh
    rw [Nat.odd_iff] at hh
    have hpos : 0 < (J ∩ (graph g p R).cut (both p S)).card := by omega
    have hmass : mass q (g.cut S) ≠ 0 := by
      unfold q
      rw [star_project_mass, mass_ind]
      exact_mod_cast hpos.ne'
    obtain ⟨e,he,hne⟩ := exists_ne_zero_of_sum_ne_zero hmass
    exact ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hne⟩,he⟩⟩
  obtain ⟨K,hK,hjoin⟩ := EJ.prune hcover
  have hle : ∀ e, ind K e ≤ q e := by
    intro e
    by_cases h : e ∈ K
    · rw [ind, ite_eq_left h]
      exact (star_integral_project J e).resolve_left (mem_filter.mp (hK h)).2
    rw [ind,ite_eq_right h]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by unfold ind; split <;> norm_num
  refine ⟨K,hjoin,?_,?_⟩
  · apply le_trans _ (hcost.trans (star_cost_split hp hx hc))
    rw [← star_project_cost]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hle e) (hc e)
  intro v hv
  have hq : mass (ind K) (g.cut {v}) ≤ p v := by
    apply le_trans (sum_le_sum (s := g.cut {v}) (fun e _ => hle e))
    change mass (project g p (ind J)) (g.cut {v}) ≤ _
    rw [star_project_mass]
    apply le_trans (star_degree _ (by intro e; unfold ind; split <;> norm_num) _ hv)
    have hh (i : Fin (p v)) : mass (ind J) ((graph g p R).cut {leaf p v i}) = 1 :=
      hw _ ((leaf_mem v i).mpr hv)
    simp [hh]
  rw [mass_ind] at hq
  exact_mod_cast hq

/-- Multi-port rounding: arbitrary positive even degree caps at
designated nonterminals, with no increase of nonnegative linear cost. -/
theorem capped (hp : ∀ v, 0 < p v) (hev : ∀ v ∈ R, Even (p v))
    (hx : EJ.Feas g T x) (hb : ∀ v ∈ R, mass x (g.cut {v}) ≤ p v)
    (hd : Disjoint T R) (hc : ∀ e, 0 ≤ c e) :
    ∃ J, Join g T J ∧ cost c (ind J) ≤ cost c x ∧
      ∀ v ∈ R, (J ∩ g.cut {v}).card ≤ p v :=
  capped_of_split hp hev hx.1 hd hc (feasible hp hx hb hd hev)
    (fun v hv k => one (g := g) (x := x) hp v hv k)

end PCTSP.MultiPortV6
