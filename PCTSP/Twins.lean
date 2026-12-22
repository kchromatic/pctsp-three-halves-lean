module

public import PCTSP.TwinForward

@[expose] public section

/-! Surcharges force unit integral degree at each prescribed terminal.
Projection uses odd-cut coverage and cancellation, so repeated edges
and loops are harmless. -/
namespace PCTSP.Twins
open Finset Model
variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : Graph V E} {T R : Finset V} {x c : E → ℚ}

def marked (g : Graph V E) (R : Finset V) (M : ℚ) (c : E → ℚ) (e : E) :=
  c e + ∑ v ∈ R, if e ∈ g.cut {v} then M else 0

def tot (g : Graph V E) (R : Finset V) (x : E → ℚ) :=
  ∑ v ∈ R, mass x (g.cut {v})

lemma total (g : Graph V E) (R : Finset V) (M : ℚ) (c x : E → ℚ) :
    cost (marked g R M c) x = cost c x + M * tot g R x := by
  unfold cost marked tot mass
  simp only [add_mul,sum_mul,sum_add_distrib]
  congr 1
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  simp [Graph.cut,sum_filter,ite_mul]

variable [Fintype V]

lemma toll (hx : EJ.Feas g T x) (hb : ∀ v ∈ R, mass x (g.cut {v}) = 1)
    (ht : R ⊆ T) (hc : ∀ e, 0 ≤ c e) :
    ∃ J, Join g T J ∧ cost c (ind J) ≤ cost c x ∧ ∀ v ∈ R, mass (ind J) (g.cut {v}) = 1 := by
  let M := cost c x + 1
  have hn : 0 ≤ cost c x := sum_nonneg fun e _ => mul_nonneg (hc e) (hx.1 e)
  have hm : 0 < M := by unfold M; linarith
  have hnn : ∀ e, 0 ≤ marked g R M c e := fun e => add_nonneg (hc _) <|
    sum_nonneg fun v _ => by split <;> first | exact hm.le | exact le_rfl
  obtain ⟨j,hj⟩ := twin_domination g T x hx.1 hx.2 _ hnn
  unfold Model.length at hj
  rw [total,total] at hj
  have he (v) (hv : v ∈ R) : 1 ≤ (j.val ∩ g.cut {v}).card := by
    have h := j.property {v}
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr (ht hv)),card_singleton] at h
    omega
  have ht' : tot g R x ≤ tot g R (ind j.val) := by
    apply sum_le_sum
    intro v hv
    rw [hb v hv,mass_ind]
    exact_mod_cast he v hv
  have hn' : 0 ≤ cost c (ind j.val) := by
    rw [cost_ind]; exact sum_nonneg fun e _ => hc e
  refine ⟨j.val,j.property,by linarith [mul_le_mul_of_nonneg_left ht' hm.le],?_⟩
  intro v hv
  by_contra hne
  rw [mass_ind] at hne
  have hne' : (j.val ∩ g.cut {v}).card ≠ 1 := by exact_mod_cast hne
  have hd : (1:ℚ) ≤ mass (ind j.val) (g.cut {v}) - mass x (g.cut {v}) := by
    rw [le_sub_iff_add_le,hb v hv,mass_ind]
    have := he v hv
    exact_mod_cast (show 1+1 ≤ (j.val ∩ g.cut {v}).card by omega)
  have hd' : 1 ≤ tot g R (ind j.val) - tot g R x := by
    unfold tot
    rw [← sum_sub_distrib]
    apply hd.trans
    apply single_le_sum (a := v) _ hv
    intro i hi
    rw [sub_nonneg,hb i hi,mass_ind]
    exact_mod_cast he _ hi
  have bound : cost c x < M := by unfold M; linarith
  linarith only [hj,hn',bound,mul_le_mul_of_nonneg_left hd' hm.le]

def base (V : Type) (c : E → ℚ) : Edge V E → ℚ :=
  Sum.elim (fun t => c t.1) (fun _ => 0)

def project (y : Edge V E → ℚ) (e : E) : ℚ :=
  ∑ i : Bool × Bool, y (.inl (e,i))

omit [DecidableEq E] [DecidableEq V] in
lemma project_cost (c : E → ℚ) (y : Edge V E → ℚ) :
    cost c (project y) = cost (base V c) y := by
  simp [project,cost,base,Fintype.sum_sum_type,Fintype.sum_prod_type,mul_sum,mul_add]

omit [DecidableEq E] in
lemma cost_split (g : Graph V E) (R : Finset V) (hx : ∀ e, 0 ≤ x e)
    (hc : ∀ e, 0 ≤ c e) :
    cost (base V c) (split g R x) ≤ cost c x := by
  rw [← project_cost]
  apply sum_le_sum
  intro e _
  refine mul_le_mul_of_nonneg_left ?_ (hc e)
  by_cases h : g.a e = g.b e
  · simpa [project,split,h] using hx e
  simp [project,split,h]
  linarith

omit [DecidableEq E] in
lemma project_mass (g : Graph V E) (R A : Finset V) (y : Edge V E → ℚ) :
    mass (project y) (g.cut A) = mass y ((graph g R).cut (both A)) := by
  have hm {α : Type} [Fintype α] [DecidableEq α] (z : α → ℚ) (H : Finset α) :
      mass z H = ∑ t, if t ∈ H then z t else 0 := by
    simp [mass,← sum_filter]
  classical
  have hinl (i : E) (j k : Bool) : Sum.inl (i,j,k) ∈ (graph g R).cut (both A) ↔ i ∈ g.cut A := by
    have hl : Sum.inl (i,j,k) ∈ (graph g R).cut (both A) ↔
        (port R (g.a i) j ∈ both A ∧ port R (g.b i) k ∉ both A) ∨
        (port R (g.b i) k ∈ both A ∧ port R (g.a i) j ∉ both A) :=
      Finset.mem_filter_univ _
    have hr : i ∈ g.cut A ↔ (g.a i ∈ A ∧ g.b i ∉ A) ∨ (g.b i ∈ A ∧ g.a i ∉ A) :=
      Finset.mem_filter_univ _
    rw [hl,hr]
    simp [both,port]
  have hinr (i : V) : Sum.inr i ∉ (graph g R).cut (both A) := by
    have hh : Sum.inr i ∈ (graph g R).cut (both A) ↔
        ((i,false) ∈ both A ∧ (i,true) ∉ both A) ∨
        ((i,true) ∈ both A ∧ (i,false) ∉ both A) := Finset.mem_filter_univ _
    rw [hh]
    simp [both]
  rw [hm,hm,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [hinr,ite_false,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro i _
  simp only [project, hinl]
  split <;> simp




open scoped symmDiff

lemma degree (h : Graph (V × Bool) (Edge V E)) (y : Edge V E → ℚ)
    (hy : ∀ e, 0 ≤ y e) (v : V) :
    mass y (h.cut (both {v})) ≤ mass y (h.cut {(v,false)}) + mass y (h.cut {(v,true)}) := by
  have he : both {v} = {(v,false)} ∆ ({(v,true)} : Finset (V × Bool)) := by
    ext ⟨w,j⟩
    cases j <;> simp [both,mem_symmDiff]
  have hs : h.cut (both {v}) ⊆ h.cut {(v,false)} ∪ h.cut {(v,true)} := by
    intro e ha
    rw [he,EJ.cut_xor] at ha
    exact mem_union.mpr <| ha.imp And.left And.left
  unfold mass
  rw [← sum_union_inter]
  exact le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => hy e))
    (sum_nonneg fun e _ => hy e)

omit [Fintype V] [Fintype E] in
lemma integral_project (J : Finset (Edge V E)) (e : E) :
    project (ind J) e = 0 ∨ 1 ≤ project (ind J) e := by
  by_cases h : ∃ i : Bool × Bool, (Sum.inl (e,i) : Edge V E) ∈ J
  · right
    obtain ⟨i,hi⟩ := h
    have hh : ind J (.inl (e,i)) = 1 := ite_eq_left hi
    rw [← hh]
    exact single_le_sum (f := fun i : Bool × Bool => ind J (.inl (e,i)))
      (fun j _ => by simp only [ind]; split <;> norm_num) (mem_univ i)
  left
  exact sum_eq_zero fun j _ => ite_eq_right (fun hj => h ⟨j,hj⟩)


/-- Simultaneous degree-two caps at any set of nonterminals. -/
theorem capped (R : Finset V) (hx : EJ.Feas g T x)
    (hb : ∀ v ∈ R, mass x (g.cut {v}) ≤ 2) (hd : Disjoint T R)
    (hc : ∀ e, 0 ≤ c e) :
    ∃ J, Model.Join g T J ∧ cost c (Model.ind J) ≤ cost c x ∧
      ∀ v ∈ R, (J ∩ g.cut {v}).card ≤ 2 := by
  let W := R ×ˢ (univ : Finset Bool)
  obtain ⟨J,hj,hcost,hw⟩ := toll (feasible hx hb hd) (R := W)
    (by rintro ⟨v,j⟩ hv; exact one g x v (mem_product.mp hv).1 j)
    (show W ⊆ terms T R from subset_union_right)
    (show ∀ e, 0 ≤ base V c e by rintro (a|a); exact hc _; exact le_rfl)
  let p := project (ind J)
  let A := univ.filter (fun e => p e ≠ 0)
  have hcover : EJ.Covers g T A := by
    intro S ho
    have hh := (odd_both hd S).mpr ho
    have hp := hj (both S)
    unfold oddCut at hh
    rw [Nat.odd_iff] at hh
    have hpos : 0 < (J ∩ (graph g R).cut (both S)).card := by omega
    have hmass : mass p (g.cut S) ≠ 0 := by
      unfold p
      rw [project_mass g R, mass_ind]
      exact_mod_cast hpos.ne'
    obtain ⟨e,he,hne⟩ := exists_ne_zero_of_sum_ne_zero hmass
    exact ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hne⟩,he⟩⟩
  obtain ⟨K,hK,hjoin⟩ := EJ.prune hcover
  have hle : ∀ e, ind K e ≤ p e := by
    intro e
    by_cases h : e ∈ K
    · rw [ind, ite_eq_left h]
      exact (integral_project J e).resolve_left (mem_filter.mp (hK h)).2
    rw [ind,ite_eq_right h]
    exact sum_nonneg fun i _ => by unfold ind; split <;> norm_num
  refine ⟨K,hjoin,?_,?_⟩
  · apply le_trans _ (hcost.trans (cost_split g R hx.1 hc))
    rw [← project_cost]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hle e) (hc e)
  intro v hv
  have hq : mass (ind K) (g.cut {v}) ≤ 2 := by
    apply le_trans (sum_le_sum (s := g.cut {v}) (fun e _ => hle e))
    change mass (project (ind J)) (g.cut {v}) ≤ _
    rw [project_mass g R]
    apply le_trans (degree _ _ (by intro e; unfold ind; split <;> norm_num) _)
    rw [hw (v,false) (mem_product.mpr ⟨hv,mem_univ _⟩),
        hw (v,true) (mem_product.mpr ⟨hv,mem_univ _⟩)]
    norm_num
  rw [mass_ind] at hq
  exact_mod_cast hq

end PCTSP.Twins


