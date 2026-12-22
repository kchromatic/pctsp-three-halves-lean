module

public import PCTSP.EJBasic
public import PCTSP.CutParity

@[expose] public section

/-! Edmonds–Johnson: contracting a nontrivial tight odd cut and gluing
the resulting convex combinations along their common crossing edge. -/

namespace PCTSP.EJ
open Finset Model

section Coupling

variable {E I K : Type} [DecidableEq E] [Fintype I] [Fintype K]
    {B : Finset E} {z : E → ℚ} {p : I → ℚ} {J : I → Finset E}

def Label (B : Finset E) (z : E → ℚ) (p : I → ℚ) (J : I → Finset E)
    (f : I → E) : Prop :=
  (∀ i, 0 < p i → J i ∩ B = {f i}) ∧
  (∀ e ∈ B, (∑ i, if f i = e then p i else 0) = z e)

/-- On a tight cut a positive-weight join must cross exactly once,
and each crossing edge has exactly its specified marginal. -/
theorem crossing_label (ht : mass z B = 1) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (ho : ∀ i, 0 < p i → Odd (J i ∩ B).card)
    (hm : ∀ e, (∑ i, p i * ind (J i) e) ≤ z e) :
    ∃ f, Label B z p J f := by
  have hnon : B.Nonempty := by
    by_contra hb
    rw [not_nonempty_iff_eq_empty.mp hb] at ht
    simp [mass] at ht
  obtain ⟨b,hb⟩ := hnon
  have hl : ∀ i ∈ (univ : Finset I), p i ≤ p i * mass (ind (J i)) B := by
    intro i _
    by_cases h : 0 < p i
    · apply le_mul_of_one_le_right (hp i)
      rw [mass_ind]
      have h' := Nat.odd_iff.mp (ho i h)
      exact_mod_cast (show 1 ≤ (J i ∩ B).card by omega)
    · rw [le_antisymm (le_of_not_gt h) (hp i), zero_mul]
  have hr : ∀ e ∈ B, (∑ i, p i * ind (J i) e) ≤ z e := fun e _ => hm e
  have he : (∑ i, p i * mass (ind (J i)) B) = ∑ e ∈ B, ∑ i, p i * ind (J i) e := by
    simp only [mass,mul_sum]
    rw [sum_comm]
  have hle := sum_le_sum hl
  have hre := sum_le_sum hr
  rw [← he] at hre
  have hsum : ∑ i, p i = ∑ e ∈ B, z e := hp1.trans ht.symm
  have hsat := (sum_eq_sum_iff_of_le hl).mp (le_antisymm hle (hre.trans hsum.ge))
  have hsat' := (sum_eq_sum_iff_of_le hr).mp
    (le_antisymm (sum_le_sum hr) (hsum.ge.trans (hle.trans he.le)))
  have hkey : ∀ i, ∃ e, 0 < p i → J i ∩ B = {e} := by
    intro i
    by_cases h : 0 < p i
    · have h1 := hsat i (mem_univ i)
      rw [mass_ind] at h1
      have hk : ((J i ∩ B).card : ℚ) = 1 :=
        mul_left_cancel₀ h.ne' (h1.symm.trans (mul_one _).symm)
      obtain ⟨e,he⟩ := card_eq_one.mp (by exact_mod_cast hk : (J i ∩ B).card = 1)
      exact ⟨e,fun _ => he⟩
    · exact ⟨b,fun h' => (h h').elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp hkey
  refine ⟨f,hf,?_⟩
  intro e he
  rw [← hsat' e he]
  apply sum_congr rfl
  intro i _
  by_cases h : 0 < p i
  · have hh : e ∈ J i ↔ f i = e := by
      have h' : e ∈ J i ∩ B ↔ e ∈ ({f i} : Finset E) := by rw [hf i h]
      simpa [he,eq_comm] using h'
    by_cases hs : f i = e <;> simp [ind,hh,hs]
  · simp [le_antisymm (le_of_not_gt h) (hp i)]

variable {q : K → ℚ} {L : K → Finset E} {f : I → E} {t : K → E}

def joint (z : E → ℚ) (p : I → ℚ) (q : K → ℚ)
    (f : I → E) (t : K → E) (i : I) (k : K) :=
  if f i = t k then p i * q k / z (f i) else 0

theorem row_sum (hp : ∀ i, 0 ≤ p i) (hf : Label B z p J f)
    (ht : Label B z q L t) (i : I) :
    (∑ k, joint z p q f t i k) = p i := by
  by_cases h : 0 < p i
  · have he : f i ∈ B :=
      (mem_inter.mp (show f i ∈ J i ∩ B by rw [hf.1 i h]; simp)).2
    have hz : 0 < z (f i) := by
      rw [← hf.2 _ he]
      apply sum_pos'
      · intro j _
        split <;> first | exact hp _ | exact le_rfl
      · exact ⟨i,mem_univ _,by simpa⟩
    calc (∑ k, joint z p q f t i k) =
        p i * (∑ k, if t k = f i then q k else 0) / z (f i) := by
          rw [mul_sum,sum_div]
          apply sum_congr rfl
          intro k _
          by_cases hk : f i = t k
          · simp [joint,hk]
          · simp [joint,hk,Ne.symm hk]
         _ = p i := by rw [ht.2 _ he]; field_simp
  · simp [joint,le_antisymm (le_of_not_gt h) (hp i)]

theorem col_sum (hq : ∀ k, 0 ≤ q k) (hf : Label B z p J f)
    (ht : Label B z q L t) (k : K) :
    (∑ i, joint z p q f t i k) = q k := by
  rw [← row_sum hq ht hf k]
  apply sum_congr rfl
  intro i _
  by_cases h : f i = t k
  · simp [joint,h,mul_comm]
  · simp [joint,h,Ne.symm h]

end Coupling

section Side

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Graph V E} {T S : Finset V} {w : V} {z : E → ℚ}

abbrev Side (S : Finset V) (w : V) := {v : V // v ∈ insert w S}

def tip (S : Finset V) (w : V) : Side S w := ⟨w,mem_insert_self _ _⟩

def project (S : Finset V) (w v : V) : Side S w :=
  if h : v ∈ S then ⟨v,mem_insert_of_mem h⟩ else tip S w

def contract (g : Graph V E) (S : Finset V) (w : V) : Graph (Side S w) E where
  a e := project S w (g.a e)
  b e := project S w (g.b e)

def terminals (T S : Finset V) (w : V) : Finset (Side S w) :=
  univ.filter (fun t => t.val = w ∨ t.val ∈ T)

omit [Fintype V] in
theorem terminals_even (hw : w ∉ S) (ho : oddCut T S) :
    Even (terminals T S w).card := by
  have he : (terminals T S w).image Subtype.val = insert w (T ∩ S) := by
    ext v
    constructor
    · intro hv
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
      rcases (mem_filter.mp ht).2 with hh|hh
      · exact mem_insert.mpr (.inl hh)
      · rcases mem_insert.mp t.property with he|hs
        · exact mem_insert.mpr (.inl he)
        · exact mem_insert.mpr (.inr (mem_inter.mpr ⟨hh,hs⟩))
    · intro hv
      rcases mem_insert.mp hv with hh|hh
      · subst v
        exact mem_image.mpr ⟨tip S w,mem_filter.mpr ⟨mem_univ _,.inl rfl⟩,rfl⟩
      · exact mem_image.mpr ⟨⟨v,mem_insert_of_mem (mem_inter.mp hh).2⟩,
          mem_filter.mpr ⟨mem_univ _,.inr (mem_inter.mp hh).1⟩,rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective,he,
    card_insert_of_notMem (by simp [hw]),Nat.even_iff]
  have h := Nat.odd_iff.mp ho
  omega

omit [Fintype V] in
theorem project_mem (A : Finset (Side S w)) (h : tip S w ∉ A) (v : V) :
    project S w v ∈ A ↔ v ∈ A.image Subtype.val := by
  constructor
  · intro hm
    by_cases hv : v ∈ S
    · exact mem_image.mpr ⟨project S w v,hm,by simp [project,hv]⟩
    · simp [project,hv,h] at hm
  · intro hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    rcases mem_insert.mp u.property with he|hs
    · have he' : u = tip S w := Subtype.ext he
      exact False.elim (h (he' ▸ hu))
    · simpa [project,hs]

omit [Fintype V] [DecidableEq E] in
theorem contract_cut (g : Graph V E) (A : Finset (Side S w)) (h : tip S w ∉ A) :
    (contract g S w).cut A = g.cut (A.image Subtype.val) := by
  ext e
  simp [Graph.cut,contract,project_mem A h]

omit [Fintype V] in
theorem contract_term (T : Finset V) (A : Finset (Side S w)) (h : tip S w ∉ A) :
    (terminals T S w ∩ A).card = (T ∩ A.image Subtype.val).card := by
  have he : (terminals T S w ∩ A).image Subtype.val = T ∩ A.image Subtype.val := by
    ext v
    constructor
    · intro hv
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
      obtain ⟨ht',ha⟩ := mem_inter.mp ht
      rcases (mem_filter.mp ht').2 with hh|hh
      · have he' : t = tip S w := Subtype.ext hh
        exact False.elim (h (he' ▸ ha))
      · exact mem_inter.mpr ⟨hh,mem_image.mpr ⟨t,ha,rfl⟩⟩
    · intro hv
      obtain ⟨ht,ha⟩ := mem_inter.mp hv
      obtain ⟨t,ht',rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨t,mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,.inr ht⟩,ht'⟩,rfl⟩
  rw [← he,card_image_of_injective _ Subtype.val_injective]

omit [Fintype V] [DecidableEq E] in
theorem contract_feas (hz : Feas g T z) (hw : w ∉ S) (ho : oddCut T S) :
    Feas (contract g S w) (terminals T S w) z := by
  have h : ∀ A : Finset (Side S w), tip S w ∉ A → oddCut (terminals T S w) A →
      1 ≤ mass z ((contract g S w).cut A) := by
    intro A ha ha'
    rw [contract_cut _ A ha]
    apply hz.2
    unfold oddCut at ha'
    rwa [contract_term T A ha] at ha'
  refine ⟨hz.1, ?_⟩
  intro A ha
  by_cases hm : tip S w ∈ A
  · rw [← compl_cut]
    exact h _ (by simp [hm]) (both_shores (terminals_even hw ho) ha)
  · exact h _ hm ha

/-- Only cuts contained in the retained shore need be tested in a partial join. -/
def Partial (g : Graph V E) (T S : Finset V) (J : Finset E) : Prop :=
  ∀ A ⊆ S, (J ∩ g.cut A).card % 2 = (T ∩ A).card % 2

omit [Fintype V] in
theorem contract_join (hw : w ∉ S) {J : Finset E}
    (hj : Join (contract g S w) (terminals T S w) J) : Partial g T S J := by
  intro A ha
  let U := (univ : Finset (Side S w)).filter (fun t => t.val ∈ A)
  have hh : tip S w ∉ U := fun h => hw (ha (mem_filter.mp h).2)
  have he : U.image Subtype.val = A := by
    ext v
    constructor
    · intro hv
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp ht).2
    · intro hv
      exact mem_image.mpr ⟨⟨v,mem_insert_of_mem (ha hv)⟩,
        mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
  have h := hj U
  rwa [contract_cut _ U hh,contract_term T U hh,he] at h

theorem side_smaller (hw : w ∉ S) (hs : 2 ≤ Sᶜ.card) :
    Fintype.card (Side S w) < Fintype.card V := by
  rw [Fintype.card_coe, card_insert_of_notMem hw]
  have := card_add_card_compl S
  omega

end Side

section Gluing

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Graph V E} {T S : Finset V} {w : V} {z : E → ℚ}

def splice (g : Graph V E) (S : Finset V) (J L : Finset E) : Finset E :=
  univ.filter (fun e => if g.a e ∈ S ∨ g.b e ∈ S then e ∈ J else e ∈ L)

theorem splice_join {J L : Finset E} (hj : Partial g T S J) (hl : Partial g T Sᶜ L)
    (he : J ∩ g.cut S = L ∩ g.cut S) : Join g T (splice g S J L) := by
  apply Contraction.of_singletons
  intro v
  unfold Contraction.n
  by_cases hv : v ∈ S
  · have hs : splice g S J L ∩ g.cut {v} = J ∩ g.cut {v} := by
      ext e
      by_cases h : e ∈ g.cut {v}
      · have hm : g.a e ∈ S ∨ g.b e ∈ S := by
          rcases Contraction.mem_cut.mp h with ⟨ha,_⟩|⟨hb,_⟩
          · left; rwa [mem_singleton.mp ha]
          · right; rwa [mem_singleton.mp hb]
        simp [h,splice,hm]
      · simp [h]
    rw [hs]
    exact hj _ (singleton_subset_iff.mpr hv)
  · have hs : splice g S J L ∩ g.cut {v} = L ∩ g.cut {v} := by
      ext e
      by_cases h : e ∈ g.cut {v}
      · by_cases hm : g.a e ∈ S ∨ g.b e ∈ S
        · have hb : e ∈ g.cut S := by
            apply Contraction.mem_cut.mpr
            rcases Contraction.mem_cut.mp h with ⟨ha,_⟩|⟨hb,_⟩
            · have hna : g.a e ∉ S := by rwa [mem_singleton.mp ha]
              exact .inr ⟨hm.resolve_left hna,hna⟩
            · have hnb : g.b e ∉ S := by rwa [mem_singleton.mp hb]
              exact .inl ⟨hm.resolve_right hnb,hnb⟩
          have hh : e ∈ J ↔ e ∈ L := by
            have hi : e ∈ J ∩ g.cut S ↔ e ∈ L ∩ g.cut S := by rw [he]
            simpa [hb] using hi
          simp [h,splice,hm,hh]
        · simp [h,splice,hm]
      · simp [h]
    rw [hs]
    exact hl _ (singleton_subset_iff.mpr (mem_compl.mpr hv))

def SideDist (g : Graph V E) (T S : Finset V) (z : E → ℚ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℚ) (J : I → Finset E),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i, 0 < p i → Partial g T S (J i)) ∧ ∀ e, (∑ i, p i * ind (J i) e) ≤ z e

omit [Fintype V] in
theorem side_distribution (hw : w ∉ S)
    (hd : Dist (contract g S w) (terminals T S w) z) :
    SideDist g T S z := by
  obtain ⟨I,hi,p,J,hp,hp1,hj,hm⟩ := hd
  exact ⟨I,hi,p,J,hp,hp1,fun i h => contract_join hw (hj i h),hm⟩

omit [Fintype V] in
theorem side_odd {J : Finset E} (h : Partial g T S J) (ho : oddCut T S) :
    Odd (J ∩ g.cut S).card := by
  rw [Nat.odd_iff,h S (Subset.refl _)]
  exact Nat.odd_iff.mp ho

local instance jointType {I K : Type} [Fintype I] [Fintype K] :
    Fintype (I × K) := ⟨univ ×ˢ univ, fun _ => mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩

theorem glue (hz : ∀ e, 0 ≤ z e) (ho : oddCut T S) (ho' : oddCut T Sᶜ)
    (ht : mass z (g.cut S) = 1) (ha : SideDist g T S z) (hb : SideDist g T Sᶜ z) :
    Dist g T z := by
  obtain ⟨I,hi,p,J,hp,hp1,hj,hpm⟩ := ha
  obtain ⟨K,hk,q,L,hq,hq1,hl,hqm⟩ := hb
  obtain ⟨f,hf⟩ := crossing_label ht hp hp1
    (fun i h => side_odd (hj i h) ho) hpm
  have hol : ∀ k, 0 < q k → Odd (L k ∩ g.cut S).card := by
    intro k h
    rw [← compl_cut]
    exact side_odd (hl k h) ho'
  obtain ⟨t,htt⟩ := crossing_label ht hq hq1 hol hqm
  refine ⟨I × K, jointType, fun a => joint z p q f t a.1 a.2,
    fun a => splice g S (J a.1) (L a.2), ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,k⟩
    dsimp only [joint]
    split
    · exact div_nonneg (mul_nonneg (hp i) (hq k)) (hz _)
    · exact le_rfl
  · rw [show (univ : Finset (I × K)) = univ ×ˢ univ from rfl,sum_product]
    exact (sum_congr rfl fun i _ => row_sum hp hf htt i).trans hp1
  · rintro ⟨i,k⟩ ha
    change 0 < joint z p q f t i k at ha
    have he : f i = t k := by
      apply Classical.byContradiction
      intro he
      simp [joint,he] at ha
    have hp' : 0 < p i := by
      apply Classical.byContradiction
      intro hp'
      simp [joint,le_antisymm (le_of_not_gt hp') (hp i)] at ha
    have hq' : 0 < q k := by
      apply Classical.byContradiction
      intro hq'
      simp [joint,le_antisymm (le_of_not_gt hq') (hq k)] at ha
    apply splice_join (hj i hp') (hl k hq')
    rw [hf.1 i hp',htt.1 k hq',he]
  · intro e
    rw [show (univ : Finset (I × K)) = univ ×ˢ univ from rfl,sum_product]
    by_cases h : g.a e ∈ S ∨ g.b e ∈ S
    · apply le_trans _ (hpm e)
      apply sum_le_sum
      intro i _
      have hm (k : K) : ind (splice g S (J i) (L k)) e = ind (J i) e := by
        simp [splice,ind,h]
      simp only [hm,← sum_mul,row_sum hp hf htt i]
      exact le_rfl
    · rw [sum_comm]
      apply le_trans _ (hqm e)
      apply sum_le_sum
      intro k _
      have hm (i : I) : ind (splice g S (J i) (L k)) e = ind (L k) e := by
        simp [splice,ind,h]
      simp only [hm,← sum_mul,col_sum hq hf htt k]
      exact le_rfl

end Gluing

/-- The nonrecursive part of the proof: either tight-shore gluing is
available somewhere or the point can be treated by local arguments. -/
def ExtremeStep : Prop :=
  ∀ (V E : Type) [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (g : Graph V E) (T : Finset V), (∀ z : E → ℚ, Feas g T z →
    ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → oddCut T S →
    mass z (g.cut S) = 1 → Dist g T z) → ∀ z, Feas g T z → Dist g T z

/-- The T-join dominant contains precisely the nonnegative points meeting
every T-odd cut, in the nontrivial direction. -/
theorem edmonds_johnson (step : ExtremeStep) (V E : Type)
    [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (g : Graph V E) (T : Finset V) (z : E → ℚ) (hz : Feas g T z) : Dist g T z := by
  suffices hh : ∀ n : ℕ, ∀ (A : Type) [DecidableEq A] [Fintype A],
      Fintype.card A = n → ∀ (G : Graph A E) (U : Finset A) (y : E → ℚ),
      Feas G U y → Dist G U y from hh _ V rfl g T z hz
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ hn G U y hy
    refine step A E G U ?_ y hy
    intro x hx S hs hs' ho hcut
    have hu : Even U.card := by
      by_cases h : Odd U.card
      · have hk := hx.2 univ (by simpa [oddCut] using h)
        have h0 : G.cut univ = ∅ := by ext; simp [Graph.cut]
        norm_num [h0,mass] at hk
      · rw [Nat.even_iff]
        rw [Nat.odd_iff] at h
        omega
    have ho' := both_shores hu ho
    have side (B : Finset A) (hb : 2 ≤ Bᶜ.card) (hob : oddCut U B) :
        SideDist G U B x := by
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < Bᶜ.card by omega)
      have hout := mem_compl.mp hw
      have hlt : Fintype.card (Side B w) < n := hn ▸ side_smaller hout hb
      exact side_distribution hout <| ih _ hlt (Side B w) rfl _ _ x (contract_feas hx hout hob)
    exact glue hx.1 ho ho' hcut (side S hs' ho) (side Sᶜ (by simpa) ho')

end PCTSP.EJ
