module

public import PCTSP.Result

@[expose] public section

/-! Arbitrary-graph unit-box endpoint integrality for an active-row method.
This proves the stopping certificate, not a machine implementation. -/
namespace PCTSP.JoinBoxV7
open Finset Model
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {g : Graph V E} {T : Finset V} {z : E → ℚ}

theorem dist (hz : EJ.Feas g T z) : EJ.Dist g T z :=
  EJ.edmonds_johnson (fun _ _ _ _ _ _ _ _ => EJ.extreme_step) V E g T z hz

omit [Fintype V] in
theorem join_mass_ge {J : Finset E} {S : Finset V}
    (hj : Join g T J) (ho : oddCut T S) : 1 ≤ mass (ind J) (g.cut S) := by
  rw [mass_ind]
  have h := hj S
  rw [oddCut, Nat.odd_iff] at ho
  have hn : 1 ≤ (J ∩ g.cut S).card := by omega
  exact_mod_cast hn

/-- Integral cover satisfying every tight odd-cut row and coordinate bound. -/
theorem tight_integral_cover (hz : EJ.Feas g T z) :
    ∃ H : Finset E,
      EJ.Feas g T (ind H) ∧
      (∀ e, z e = 0 → ind H e = 0) ∧
      (∀ e, z e = 1 → ind H e = 1) ∧
      ∀ S, oddCut T S → mass z (g.cut S) = 1 →
        mass (ind H) (g.cut S) = 1 := by
  obtain ⟨I,fi,p,J,hp,hs,hj,he⟩ := dist hz
  letI : Fintype I := fi
  let q : E → ℚ := fun e => ∑ i, p i * ind (J i) e
  have hq (e : E) : q e ≤ z e := he e
  obtain ⟨i,hi,hine⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ i, p i ≠ 0 by rw [hs]; norm_num)
  have hip : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hine)
  have atom (e : E) : p i * ind (J i) e ≤ q e := by
    exact single_le_sum (f := fun j => p j * ind (J j) e)
      (fun j _ => mul_nonneg (hp j) (by unfold ind; split <;> norm_num)) hi
  have hzero (e : E) (hh : z e = 0) : e ∉ J i := by
    intro hm
    have := (atom e).trans (hq e)
    simp [ind,hm,hh] at this
    linarith
  have hmavg (S : Finset V) :
      mass q (g.cut S) = ∑ j, p j * mass (ind (J j)) (g.cut S) := by
    simp only [mass,q,mul_sum]
    rw [sum_comm]
  have avg_ge (S : Finset V) (ho : oddCut T S) :
      1 ≤ mass q (g.cut S) := by
    rw [hmavg, ← hs]
    conv_lhs => rw [show (∑ j, p j) = ∑ j, p j * 1 by simp]
    apply sum_le_sum
    intro j _
    rcases (hp j).eq_or_lt with h0|h1
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (join_mass_ge (hj j h1) ho) (hp j)
  have tight (S : Finset V) (ho : oddCut T S) (ht : mass z (g.cut S) = 1) :
      mass q (g.cut S) = 1 := by
    apply le_antisymm _ (avg_ge S ho)
    rw [← ht]
    exact sum_le_sum fun e _ => hq e
  have tightatom (S : Finset V) (ho : oddCut T S) (ht : mass z (g.cut S) = 1) :
      mass (ind (J i)) (g.cut S) = 1 := by
    apply le_antisymm _ (join_mass_ge (hj i hip) ho)
    by_contra! hbad
    have hlt : ∑ j, p j * 1 < ∑ j, p j * mass (ind (J j)) (g.cut S) := by
      apply sum_lt_sum
      · intro j _
        rcases (hp j).eq_or_lt with h0|h1
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left (join_mass_ge (hj j h1) ho)
            (hp j)
      · exact ⟨i,hi,mul_lt_mul_of_pos_left hbad hip⟩
    simp only [mul_one,hs,← hmavg,tight S ho ht] at hlt
    exact (lt_irrefl _ hlt)
  have tightcoord (S : Finset V) (ho : oddCut T S) (ht : mass z (g.cut S) = 1)
      (e : E) (heS : e ∈ g.cut S) : q e = z e := by
    apply le_antisymm (hq e)
    by_contra! hbad
    have hlt : mass q (g.cut S) < mass z (g.cut S) :=
      sum_lt_sum (fun j _ => hq j) ⟨e,heS,hbad⟩
    rw [tight S ho ht,ht] at hlt
    exact (lt_irrefl _ hlt)
  have one_tight (S : Finset V) (ho : oddCut T S) (ht : mass z (g.cut S) = 1)
      (e : E) (heS : e ∈ g.cut S) (h1 : z e = 1) : e ∈ J i := by
    by_contra hn
    have hb (j : I) : p j * ind (J j) e ≤ p j * 1 := by
      apply mul_le_mul_of_nonneg_left _ (hp j)
      unfold ind
      split <;> norm_num
    have hlt : q e < ∑ j, p j * 1 := by
      apply sum_lt_sum (fun j _ => hb j)
      exact ⟨i,hi,by simpa [ind,hn] using hip⟩
    simp only [mul_one,hs,tightcoord S ho ht e heS,h1] at hlt
    exact (lt_irrefl _ hlt)
  let H := J i ∪ univ.filter (fun e => z e = 1)
  have hsub : J i ⊆ H := subset_union_left
  refine ⟨H,⟨fun e => by unfold ind; split <;> norm_num,?_⟩,?_,?_,?_⟩
  · intro S ho
    apply (join_mass_ge (hj i hip) ho).trans
    rw [mass_ind,mass_ind]
    exact_mod_cast card_le_card (inter_subset_inter hsub (Subset.refl _))
  · intro e h
    have hnot : e ∉ H := by simp [H,hzero e h,h]
    simp [ind,hnot]
  · intro e h
    have hmem : e ∈ H := by simp [H,h]
    simp [ind,hmem]
  · intro S ho ht
    have hsame : H ∩ g.cut S = J i ∩ g.cut S := by
      ext e
      simp only [H,mem_inter,mem_union,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨h|h,heS⟩
        · exact ⟨h,heS⟩
        · exact ⟨one_tight S ho ht e heS h,heS⟩
      · rintro ⟨h,heS⟩
        exact ⟨Or.inl h,heS⟩
    rw [mass_ind,hsame,← mass_ind]
    exact tightatom S ho ht

/-- Uniqueness under tight coordinate and odd-cut equations implies a
binary vector. Full active-row rank suffices for the stopping test. -/
theorem integral_of_unique_tight (hz : EJ.Feas g T z)
    (hu : ∀ v : E → ℚ,
      (∀ e, z e = 0 → v e = 0) →
      (∀ e, z e = 1 → v e = 1) →
      (∀ S, oddCut T S → mass z (g.cut S) = 1 → mass v (g.cut S) = 1) →
      v = z) : ∃ H : Finset E, EJ.Feas g T (ind H) ∧ z = ind H := by
  obtain ⟨H,hH,h0,h1,ht⟩ := tight_integral_cover hz
  exact ⟨H,hH,(hu _ h0 h1 ht).symm⟩

end PCTSP.JoinBoxV7
