module

public import PCTSP.TwinBasic

@[expose] public section

/-! The fractional split: cuts either respect all pairs or already
receive one unit from one separated pair and its external incidences. -/
namespace PCTSP.Twins
open Finset Model
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {T R : Finset V} {x : E → ℚ} {S : Finset (V × Bool)}

private lemma cut_inl (g : Graph V E) (R : Finset V) (S : Finset (V × Bool))
    (e : E) (i j : Bool) : Sum.inl (e,i,j) ∈ (graph g R).cut S ↔
    (port R (g.a e) i ∈ S ∧ port R (g.b e) j ∉ S) ∨
    (port R (g.b e) j ∈ S ∧ port R (g.a e) i ∉ S) := by
  exact Finset.mem_filter_univ _

private lemma cut_inr (g : Graph V E) (R : Finset V) (S : Finset (V × Bool))
    (v : V) : Sum.inr v ∈ (graph g R).cut S ↔
    ((v,false) ∈ S ∧ (v,true) ∉ S) ∨ ((v,true) ∈ S ∧ (v,false) ∉ S) := by
  exact Finset.mem_filter_univ _

private def extmass (g : Graph V E) (R : Finset V) (x : E → ℚ) (S : Finset (V × Bool))
    (e : E) (i j : Bool) : ℚ :=
  if Sum.inl (e,i,j) ∈ (graph g R).cut S then split g R x (.inl (e,i,j)) else 0

private def linkmass (g : Graph V E) (R : Finset V) (x : E → ℚ) (S : Finset (V × Bool))
    (v : V) : ℚ :=
  if Sum.inr v ∈ (graph g R).cut S then split g R x (.inr v) else 0

private lemma decomp (g : Graph V E) (R : Finset V) (x : E → ℚ) (S : Finset (V × Bool)) :
    mass (split g R x) ((graph g R).cut S) =
      (∑ e, ∑ i, ∑ j, extmass g R x S e i j) + ∑ v, linkmass g R x S v := by
  have he (H : Finset (Edge V E)) :
      mass (split g R x) H = ∑ t, if t ∈ H then split g R x t else 0 := by
    simp [mass,← sum_filter]
  rw [he,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,extmass,linkmass]

private lemma respect (g : Graph V E) (x : E → ℚ) (h : intact R S) :
    mass (split g R x) ((graph g R).cut S) = mass x (g.cut (bottom S)) := by
  have he (v : V) (i : Bool) : port R v i ∈ S ↔ v ∈ bottom S := by
    by_cases hv : v ∈ R
    · cases i <;> simp [hv,port,bottom,h v hv]
    · simp [hv,port,bottom]
  have hl (v : V) : linkmass g R x S v = 0 := by
    by_cases hv : v ∈ R
    · simp [linkmass,cut_inr,h v hv]
    · simp [linkmass,split,hv]
  rw [decomp]
  simp only [hl,sum_const_zero,add_zero]
  unfold mass
  rw [Graph.cut,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases eq : g.a e = g.b e
  · simp [extmass,split,eq]
  · have hh (i j : Bool) : Sum.inl (e,i,j) ∈ (graph g R).cut S ↔
        (g.a e ∈ bottom S ∧ g.b e ∉ bottom S) ∨ (g.b e ∈ bottom S ∧ g.a e ∉ bottom S) := by
      simp only [cut_inl,he]
    simp only [Fintype.sum_bool,extmass,hh,split,Sum.elim_inl,eq,ite_false]
    split <;> ring

private lemma partner {v : V} (hv : v ∈ R) (sep : ¬ ((v,false) ∈ S ↔ (v,true) ∈ S))
    (g : Graph V E) (x : E → ℚ) :
    linkmass g R x S v = 1 - mass x (g.cut {v}) / 2 := by
  have he : Sum.inr v ∈ (graph g R).cut S := by
    by_cases h : (v,false) ∈ S
    · have h' : (v,true) ∉ S := fun h' => sep ⟨fun _ => h',fun _ => h⟩
      simp [cut_inr,h,h']
    · have h' : (v,true) ∈ S := by_contra fun h' => sep (iff_of_false h h')
      simp [cut_inr,h,h']
  simp [linkmass,he,split,hv]

private lemma half {v : V} (hv : v ∈ R) (sep : ¬ ((v,false) ∈ S ↔ (v,true) ∈ S))
    (x : E → ℚ) {e : E} (h : e ∈ g.cut {v}) :
    (∑ i, ∑ j, extmass g R x S e i j) = x e / 2 := by
  simp only [Graph.cut,mem_filter,mem_univ,true_and,mem_singleton] at h
  have hn : g.a e ≠ g.b e := by
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact fun eq => h2 (eq.symm.trans h1)
    · exact fun eq => h2 (eq.trans h1)
  have ss : (v,false) ∈ S ↔ (v,true) ∉ S := by tauto
  rcases h with ⟨h1,_⟩|⟨h1,_⟩
  · have pair (j : Bool) : ∑ i, extmass g R x S e i j = x e / 4 := by
      simp only [Fintype.sum_bool,extmass,split,Sum.elim_inl,hn,ite_false,cut_inl,h1,port,hv,ite_true,ss]
      split_ifs <;> first | ring1 | tauto
    rw [sum_comm]
    simp only [pair,Fintype.sum_bool]
    ring
  · have pair (i : Bool) : ∑ j, extmass g R x S e i j = x e / 4 := by
      simp only [Fintype.sum_bool,extmass,split,Sum.elim_inl,hn,ite_false,cut_inl,h1,port,hv,ite_true,ss]
      split_ifs <;> first | ring1 | tauto
    simp only [pair,Fintype.sum_bool]
    ring

theorem feasible (hx : EJ.Feas g T x)
    (hb : ∀ v ∈ R, mass x (g.cut {v}) ≤ 2) (hd : Disjoint T R) :
    EJ.Feas (graph g R) (terms T R) (split g R x) := by
  have hn := split_nonneg hx.1 hb
  refine ⟨hn,?_⟩
  intro S hs
  by_cases h : intact R S
  · rw [respect g x h]
    exact hx.2 _ ((intact_odd hd h).mp hs)
  unfold intact at h
  push_neg at h
  obtain ⟨v,hv,hs'⟩ := h
  have sep : ¬ ((v,false) ∈ S ↔ (v,true) ∈ S) := by tauto
  rw [decomp]
  have hl : 1 - mass x (g.cut {v}) / 2 ≤ ∑ w, linkmass g R x S w := by
    rw [← partner hv sep]
    apply single_le_sum _ (mem_univ v)
    intro w _
    unfold linkmass
    split <;> first | apply hn | exact le_rfl
  have he : mass x (g.cut {v}) / 2 ≤ ∑ e, ∑ i, ∑ j, extmass g R x S e i j := by
    unfold mass
    rw [Finset.sum_div]
    refine le_trans (b := ∑ e ∈ g.cut {v}, ∑ i, ∑ j, extmass g R x S e i j)
      (le_of_eq (sum_congr rfl fun e he => (half hv sep x he).symm)) ?_
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro e _ _
    apply sum_nonneg; intro i _; apply sum_nonneg; intro j _
    unfold extmass
    split <;> first | apply hn | exact le_rfl
  linarith only [he,hl]

theorem one (g : Graph V E) (x : E → ℚ) (v : V) (hv : v ∈ R) (j : Bool) :
    mass (split g R x) ((graph g R).cut {(v,j)}) = 1 := by
  let S : Finset (V × Bool) := {(v,j)}
  have sep : ¬ ((v,false) ∈ S ↔ (v,true) ∈ S) := by cases j <;> simp [S]
  have hl : (∑ w, linkmass g R x S w) = 1 - mass x (g.cut {v}) / 2 := by
    rw [sum_eq_single v]
    · exact partner hv sep _ _
    · intro w _ hw; simp [linkmass,S,cut_inr,hw]
    · simp
  have he : (∑ e, ∑ i, ∑ k, extmass g R x S e i k) = mass x (g.cut {v}) / 2 := by
    unfold mass
    rw [Finset.sum_div]
    refine Eq.trans (sum_subset (subset_univ (g.cut {v})) ?_).symm
      (sum_congr rfl (fun e he => half hv sep x he))
    intro e _ he
    by_cases h : g.a e = g.b e
    · simp [extmass,split,h]
    have ha : g.a e ≠ v := by
      intro hh
      exact he (mem_filter.mpr ⟨mem_univ _,.inl ⟨mem_singleton.mpr hh,
        fun hb => h (hh.trans (mem_singleton.mp hb).symm)⟩⟩)
    have hb : g.b e ≠ v := by
      intro hh
      exact he (mem_filter.mpr ⟨mem_univ _,.inr ⟨mem_singleton.mpr hh,
        fun ha => h ((mem_singleton.mp ha).trans hh.symm)⟩⟩)
    simp [extmass,S,cut_inl,port,ha,hb]
  rw [decomp g R x S,he,hl]
  ring

end PCTSP.Twins
