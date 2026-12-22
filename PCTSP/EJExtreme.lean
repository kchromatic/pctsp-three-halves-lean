module

public import PCTSP.EJBasic
public import PCTSP.EJIntegral
public import PCTSP.EJMix
public import PCTSP.EJPerturb
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# The singleton-tight case of the odd-cut polyhedron

Take a point with only singleton (or co-singleton) tight odd cuts. A
nonintegral edge either allows a perturbation, or the incidence operator
on the fractional edges is square and invertible with exactly two
incidences at every row and column. The latter is ruled out by a counting
argument with a single column of the inverse.
-/

namespace PCTSP.EJ
open Finset Model

namespace Extreme
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def frac (z : E → ℚ) : Finset E := univ.filter fun e => 0 < z e ∧ z e < 1

def row (g : Graph V E) (F : Finset E) (v : V) : Finset E := F ∩ g.cut {v}

def col (g : Graph V E) (R : Finset V) (e : E) : Finset V :=
  R.filter fun v => e ∈ g.cut {v}

def active (g : Graph V E) (T : Finset V) (z : E → ℚ) : Finset V :=
  T.filter fun v => mass z (g.cut {v}) = 1 ∧ (row g (frac z) v).Nonempty

variable {g : Graph V E} {T R : Finset V} {z : E → ℚ} {v : V} {e : E} {F : Finset E}

omit [Fintype V] [DecidableEq E] in
lemma mem_frac : e ∈ frac z ↔ 0 < z e ∧ z e < 1 := by simp [frac]

omit [Fintype V] in
lemma mem_row : e ∈ row g F v ↔ e ∈ F ∧ e ∈ g.cut {v} := mem_inter

omit [Fintype V] in
lemma mem_col : v ∈ col g R e ↔ v ∈ R ∧ e ∈ g.cut {v} := mem_filter

omit [Fintype V] in
lemma mem_active : v ∈ active g T z ↔
    v ∈ T ∧ mass z (g.cut {v}) = 1 ∧ (row g (frac z) v).Nonempty := mem_filter

omit [Fintype V] in
lemma row_mass (hz : Feas g T z) (hv : v ∈ active g T z) (he : e ∈ g.cut {v})
    (hp : 0 < z e) : e ∈ frac z := by
  obtain ⟨_,ht,i,hi⟩ := mem_active.mp hv
  obtain ⟨hif, hic⟩ := mem_row.mp hi
  by_cases h : e = i
  · exact h.symm ▸ hif
  have hsub : ({e,i} : Finset E) ⊆ g.cut {v} := insert_subset he (singleton_subset_iff.mpr hic)
  have hsum : ∑ f ∈ ({e,i} : Finset E), z f ≤ mass z (g.cut {v}) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => hz.1 f)
  rw [sum_pair h,ht] at hsum
  exact mem_frac.mpr ⟨hp, by linarith [(mem_frac.mp hif).1]⟩

omit [Fintype V] in
lemma two_row (hz : Feas g T z) (hv : v ∈ active g T z) :
    2 ≤ (row g (frac z) v).card := by
  obtain ⟨_,ht,e,he⟩ := mem_active.mp hv
  have hh : mass z (g.cut {v}) = ∑ i ∈ row g (frac z) v, z i := by
    symm
    apply sum_subset inter_subset_right
    intro i hi h
    exact le_antisymm (not_lt.mp fun hp => h (mem_row.mpr ⟨row_mass hz hv hi hp,hi⟩)) (hz.1 i)
  by_contra h
  have heq : row g (frac z) v = {e} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr he) (by simp; omega)).symm
  rw [heq,sum_singleton] at hh
  linarith [(mem_frac.mp (mem_row.mp he).1).2]

omit [Fintype V] in
lemma col_subset (g : Graph V E) (R : Finset V) (e : E) :
    col g R e ⊆ {g.a e, g.b e} := by
  intro v hv
  have h := (mem_col.mp hv).2
  simp [Graph.cut] at h
  rcases h with ⟨h,_⟩ | ⟨h,_⟩ <;> simp [h]

omit [Fintype V] in
lemma col_bound (g : Graph V E) (R : Finset V) (e : E) : (col g R e).card ≤ 2 := by
  refine (card_le_card (col_subset g R e)).trans ?_
  exact (card_insert_le _ _).trans (by simp)

omit [Fintype V] in
lemma double_count (g : Graph V E) (R : Finset V) (F : Finset E) :
    ∑ v ∈ R, (row g F v).card = ∑ e ∈ F, (col g R e).card := by
  calc
    _ = ∑ v ∈ R, ∑ e ∈ F, if e ∈ g.cut {v} then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro v _
      simp [row, ← sum_filter, filter_mem_eq_inter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      simp [col, ← sum_filter]

omit [Fintype V] in
lemma count_bound (hz : Feas g T z) :
    (active g T z).card ≤ (frac z).card ∧
    ((active g T z).card = (frac z).card →
      (∀ v ∈ active g T z, (row g (frac z) v).card = 2) ∧
      (∀ e ∈ frac z, (col g (active g T z) e).card = 2)) := by
  let R := active g T z
  let F := frac z
  have hr : ∑ _v ∈ R, (2 : ℕ) ≤ ∑ v ∈ R, (row g F v).card :=
    sum_le_sum fun _ hv => two_row hz hv
  have hc : ∑ e ∈ F, (col g R e).card ≤ ∑ _e ∈ F, (2 : ℕ) :=
    sum_le_sum fun e _ => col_bound _ _ _
  have he := double_count g R F
  have hr' : ∑ _v ∈ R, (2 : ℕ) = R.card * 2 := by simp
  have hc' : ∑ _e ∈ F, (2 : ℕ) = F.card * 2 := by simp
  change R.card ≤ F.card ∧ (R.card = F.card → _)
  constructor
  · omega
  intro hcard
  constructor
  · intro v hv
    by_contra h
    have hlt : ∑ _v ∈ R, (2 : ℕ) < ∑ v ∈ R, (row g F v).card :=
      sum_lt_sum (fun _ hw => two_row hz hw)
        ⟨v,hv,lt_of_le_of_ne (two_row hz hv) (Ne.symm h)⟩
    omega
  · intro e he'
    by_contra h
    have hlt : ∑ i ∈ F, (col g R i).card < ∑ _i ∈ F, (2 : ℕ) :=
      sum_lt_sum (fun i _ => col_bound _ _ _) ⟨e,he',lt_of_le_of_ne (col_bound _ _ _) h⟩
    omega

omit [Fintype V] in
def ext (F : Finset E) (x : F → ℚ) (e : E) := if h : e ∈ F then x ⟨e,h⟩ else 0

def mat (g : Graph V E) (F : Finset E) (R : Finset V) : (F → ℚ) →ₗ[ℚ] (R → ℚ) where
  toFun x v := ∑ e ∈ row g F v, ext F x e
  map_add' x y := by
    funext v
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro e he
    simp [ext,(mem_row.mp he).1]
  map_smul' c x := by
    funext v
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro e he
    simp [ext,(mem_row.mp he).1]


omit [Fintype V] in
lemma handshake (g : Graph V E) (F : Finset E) (R : Finset V)
    (hc : ∀ e ∈ F, (col g R e).card = 2) (P : E → Prop) [DecidablePred P] :
    ∑ v ∈ R, ∑ e ∈ row g F v, (if P e then (1 : ℕ) else 0) = (F.filter P).card * 2 := by
  calc
    _ = ∑ v ∈ R, (row g (F.filter P) v).card := by
      apply sum_congr rfl
      intro v _
      have h : (row g F v).filter P = row g (F.filter P) v := by
        ext e
        simp [row,and_assoc,and_comm,and_left_comm]
      rw [← sum_filter,h]
      simp
    _ = ∑ e ∈ F.filter P, (col g R e).card := double_count _ _ _
    _ = ∑ _e ∈ F.filter P, (2 : ℕ) :=
      sum_congr rfl fun e he => hc e (mem_filter.mp he).1
    _ = _ := by simp

omit [Fintype V] in
lemma both_marked (hc : ∀ e ∈ F, (col g R e).card = 2) (P : E → Prop) [DecidablePred P]
    {s : V} (hs : s ∈ R) {a b : E} (hab : a ≠ b) (hpair : row g F s = {a,b}) (ha : P a)
    (hrest : ∀ v ∈ R, v ≠ s →
      ∃ e f, e ≠ f ∧ row g F v = {e,f} ∧ (P e ↔ P f)) : P b := by
  by_contra hb
  let N := fun v => ∑ e ∈ row g F v, if P e then (1 : ℕ) else 0
  have hcount : ∑ v ∈ R, N v = #((R.filter fun v => N v = 2)) * 2 + 1 := by
    calc
      _ = ∑ v ∈ R, ((if N v = 2 then 2 else 0) + (if v = s then 1 else 0)) := by
        apply sum_congr rfl
        intro v hv
        by_cases h : v = s
        · subst v; simp only [N,hpair,sum_pair hab]; simp [ha,hb]
        obtain ⟨e,f,hef,heq,he⟩ := hrest v hv h
        by_cases hp : P e
        · simp only [N,heq,sum_pair hef]; simp [h,hp,he.mp hp]
        · simp only [N,heq,sum_pair hef]; simp [h,hp,mt he.mpr hp]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp [hs]
  have htotal : ∑ v ∈ R, N v = (F.filter P).card * 2 := handshake _ _ _ hc P
  omega

omit [Fintype V] in
lemma closed_set (hz : Feas g T z)
    (hc : ∀ e ∈ frac z, (col g (active g T z) e).card = 2)
    (U : Finset V) (hu : U ⊆ active g T z)
    (P : E → Prop) (hconst : ∀ v ∈ active g T z, ∀ e ∈ row g (frac z) v, v ∈ U ↔ P e) :
    ¬ Odd U.card := by
  intro hodd
  have hsub : U ⊆ T := hu.trans (filter_subset _ _)
  have hlo := hz.2 U (by rw [oddCut, inter_eq_right.mpr hsub]; exact hodd)
  have hstep (i j : V) (hi : i ∈ U) (e : E)
      (hei : e ∈ g.cut {i}) (hej : e ∈ g.cut {j}) (hij : {g.a e,g.b e} = ({i,j} : Finset V))
      (hp : 0 < z e) : j ∈ U := by
    have hfr := row_mass hz (hu hi) hei hp
    have hcol : col g (active g T z) e = {i,j} := by
      apply eq_of_subset_of_card_le
      · rw [← hij]; exact col_subset _ _ _
      · rw [hc _ hfr]; exact (card_insert_le _ _).trans (by simp)
    have hj := (mem_col.mp (show j ∈ col g (active g T z) e by rw [hcol]; simp)).1
    exact (hconst j hj e (mem_row.mpr ⟨hfr,hej⟩)).mpr
      ((hconst i (hu hi) e (mem_row.mpr ⟨hfr,hei⟩)).mp hi)
  have hm : mass z (g.cut U) = 0 := by
    apply sum_eq_zero
    intro e he
    by_contra hn
    have hp := lt_of_le_of_ne (hz.1 e) (Ne.symm hn)
    rcases (mem_filter.mp he).2 with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · have h : g.b e ≠ g.a e := by rintro h; exact hb (h.symm ▸ ha)
      exact hb (hstep _ _ ha e (by simp [Graph.cut,h]) (by simp [Graph.cut,Ne.symm h]) rfl hp)
    · have h : g.a e ≠ g.b e := by rintro h; exact ha (h.symm ▸ hb)
      exact ha (hstep _ _ hb e (by simp [Graph.cut,h]) (by simp [Graph.cut,Ne.symm h])
        (by rw [pair_comm]) hp)
  linarith

omit [Fintype V] in
lemma no_column (hz : Feas g T z)
    (hc : ∀ e ∈ frac z, (col g (active g T z) e).card = 2)
    (hr : ∀ v ∈ active g T z, (row g (frac z) v).card = 2)
    {s : V} (hs : s ∈ active g T z) (x : E → ℚ)
    (hx : ∀ v ∈ active g T z, ∑ i ∈ row g (frac z) v, x i = if v = s then 1 else 0) : False := by
  let F := frac z
  let R := active g T z
  obtain ⟨a,b,hab,hab'⟩ := card_eq_two.mp (hr s hs)
  have hsx := hx s hs
  rw [hab',sum_pair hab,ite_eq_left rfl] at hsx
  have hh : x b ^ 2 = x a ^ 2 := by
    apply both_marked hc (fun e => x e ^ 2 = x a ^ 2) hs hab hab' rfl
    intro v hv hne
    obtain ⟨i,j,hij,heq⟩ := card_eq_two.mp (hr v hv)
    have hh := hx v hv
    rw [heq,sum_pair hij,ite_eq_right hne] at hh
    refine ⟨i,j,hij,heq,?_⟩
    rw [show x i = -x j by linarith, neg_sq]
  have ha : x a = 1/2 := by nlinarith [congrArg (fun r : ℚ => r * (x a - x b)) hsx]
  have hb : x b = 1/2 := by linarith
  let P := fun e => x e = 1/2 ∨ x e = -(1/2)
  let U := R.filter fun v => ∃ e ∈ row g F v, P e
  have hu : U ⊆ R := filter_subset _ _
  have aux (v : V) (hv : v ∈ R) :
      (∀ e ∈ row g F v, v ∈ U ↔ P e) ∧
      (∑ e ∈ row g F v, if x e = 1/2 then (1 : ℕ) else 0) =
        (if v ∈ U then 1 else 0) + (if v = s then 1 else 0) := by
    by_cases h : v = s
    · subst v
      have hU : s ∈ U := mem_filter.mpr ⟨hs,a,by rw [show row g F s = {a,b} from hab']; simp,
        Or.inl ha⟩
      rw [show row g F s = {a,b} from hab']
      rw [sum_pair hab]
      simp [hU,hab,ha,hb,P]
    obtain ⟨i,j,hij,heq⟩ := card_eq_two.mp (hr v hv)
    have ht := hx v hv
    rw [heq,sum_pair hij,ite_eq_right h] at ht
    have hxi : x i = -x j := by linarith
    have hU : v ∈ U ↔ P i ∨ P j := by
      simp [U,hv,show row g F v = {i,j} from heq]
    rw [show row g F v = {i,j} from heq,sum_pair hij]
    by_cases hj : x j = 1/2
    · norm_num [hU,hij,P,h,hxi,hj]
    by_cases hj' : x j = -(1/2)
    · norm_num [hU,hij,P,h,hxi,hj']
    have hi : x i ≠ 1/2 := fun eq => hj' (by linarith)
    have hi' : x i ≠ -(1/2) := fun eq => hj (by linarith)
    simp [hU,hij,P,h,hi,hj,hi',hj',-one_div]
  have he := handshake g F R hc (fun e => x e = 1/2)
  have hsum : ∑ v ∈ R, ∑ e ∈ row g F v, (if x e = 1/2 then (1 : ℕ) else 0) =
      U.card + 1 := by
    calc
      _ = ∑ v ∈ R, ((if v ∈ U then 1 else 0) + (if v = s then 1 else 0)) :=
        sum_congr rfl fun v hv => (aux v hv).2
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hu]
        simp [show s ∈ R from hs]
  apply closed_set hz hc U hu P (fun v hv => (aux v hv).1)
  rw [Nat.odd_iff]
  omega


omit [Fintype V] in
/-- The incidence matrix on the fractional edges cannot have independent
columns: in the square case a unit vector would be in its range. -/
lemma not_injective (hz : Feas g T z) (hpos : (frac z).Nonempty) :
    ¬ Function.Injective (mat g (frac z) (active g T z)) := by
  intro hi
  obtain ⟨hl,heq⟩ := count_bound hz
  have hb : (frac z).card ≤ (active g T z).card := by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi
  have hh := le_antisymm hl hb
  obtain ⟨hr,hc⟩ := heq hh
  have hdim : Module.finrank ℚ (frac z → ℚ) = Module.finrank ℚ (active g T z → ℚ) := by
    simp [Module.finrank_pi,hh]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  obtain ⟨s,hmem⟩ := card_pos.mp (show 0 < (active g T z).card by rw [hh]; exact card_pos.mpr hpos)
  obtain ⟨x,hx⟩ := hs (fun v => if v.val = s then 1 else 0)
  exact no_column hz hc hr hmem (ext _ x) (fun v hv => congrFun hx ⟨v,hv⟩)

omit [Fintype V] in
lemma direction (hz : Feas g T z) (hpos : (frac z).Nonempty) :
    ∃ d : E → ℚ, (∃ e, d e ≠ 0) ∧ (∀ e, e ∉ frac z → d e = 0) ∧
      ∀ v ∈ active g T z, mass d (g.cut {v}) = 0 := by
  have hh := not_injective hz hpos
  unfold Function.Injective at hh
  push_neg at hh
  obtain ⟨a,b,he,hne⟩ := hh
  let d := ext (frac z) (a-b)
  have hs (e : E) (h : e ∉ frac z) : d e = 0 := by simp [d,ext,h]
  refine ⟨d, ?_, hs, ?_⟩
  · by_contra hn
    apply hne
    funext e
    have hz' : d e = 0 := by_contra fun h => hn ⟨_,h⟩
    simpa [d,ext,sub_eq_zero] using hz'
  · intro v hv
    have hd : mat g (frac z) (active g T z) (a-b) = 0 := by rw [map_sub,he,sub_self]
    have hr : ∑ i ∈ row g (frac z) v, d i = 0 := congrFun hd ⟨v,hv⟩
    rw [← hr]
    symm
    apply sum_subset inter_subset_right
    intro i hi h
    exact hs i (fun hfr => h (mem_row.mpr ⟨hfr,hi⟩))

omit [Fintype V] in
lemma small_tight {S : Finset V} {d : E → ℚ}
    (hs : S.card < 2) (ho : oddCut T S) (ht : mass z (g.cut S) = 1)
    (hd : ∀ e, e ∉ frac z → d e = 0)
    (hzero : ∀ v ∈ active g T z, mass d (g.cut {v}) = 0) : mass d (g.cut S) = 0 := by
  have hp : (T ∩ S).Nonempty := card_pos.mp (Odd.pos ho)
  obtain ⟨v,hv⟩ := hp
  obtain ⟨hT,hS⟩ := mem_inter.mp hv
  have heq : S = {v} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hS) (by simp; omega)).symm
  subst S
  by_cases hn : (row g (frac z) v).Nonempty
  · exact hzero v (mem_active.mpr ⟨hT,ht,hn⟩)
  apply sum_eq_zero
  intro i hi
  exact hd i fun hf => hn ⟨i,mem_row.mpr ⟨hf,hi⟩⟩

omit [DecidableEq E] in
lemma even_T (hz : Feas g T z) : Even T.card := by
  rw [← Nat.not_odd_iff_even]
  intro ho
  have h := hz.2 univ (by simpa [oddCut] using ho)
  have hcut : g.cut univ = ∅ := by ext; simp [Graph.cut]
  norm_num [hcut,mass] at h

lemma tight_direction (hz : Feas g T z) (hpos : (frac z).Nonempty)
    (hs : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → oddCut T S →
      mass z (g.cut S) = 1 → Dist g T z) (hno : ¬ Dist g T z) :
    ∃ d : E → ℚ, (∃ e, d e ≠ 0) ∧ (∀ e, z e = 0 → d e = 0) ∧
      ∀ S, oddCut T S → mass z (g.cut S) = 1 → mass d (g.cut S) = 0 := by
  obtain ⟨d,hne,hd,hzero⟩ := direction hz hpos
  refine ⟨d,hne,fun e he => hd e (by simp [mem_frac,he]),?_⟩
  intro S ho ht
  by_cases h : 2 ≤ S.card
  · have hl : Sᶜ.card < 2 := lt_of_not_ge fun h' => hno (hs S h h' ho ht)
    rw [← compl_cut g S]
    exact small_tight hl (both_shores (even_T hz) ho) (by rw [compl_cut]; exact ht) hd hzero
  · exact small_tight (lt_of_not_ge h) ho ht hd hzero


lemma combine {d : E → ℚ} (hz : Feas g T z)
    (ih : ∀ w, Feas g T w → slackCount g T w < slackCount g T z → Dist g T w)
    (hne : ∃ e, d e ≠ 0) (hd : ∀ e, z e = 0 → d e = 0)
    (ht : ∀ S, oddCut T S → mass z (g.cut S) = 1 → mass d (g.cut S) = 0) :
    Dist g T z := by
  have pos (hp : ∃ e, d e < 0) :
      ∃ δ : ℚ, 0 < δ ∧ Dist g T (fun e => z e + δ * d e) := by
    obtain ⟨δ, hδ, hf, hl⟩ := perturb hz hd ht hp
    exact ⟨δ,hδ,ih _ hf hl⟩
  have neg (hn : ∃ e, 0 < d e) :
      ∃ δ : ℚ, 0 < δ ∧ Dist g T (fun e => z e + δ * (-d e)) := by
    have hd' : ∀ e, z e = 0 → -d e = 0 := fun e he => neg_eq_zero.mpr (hd e he)
    have ht' : ∀ S, oddCut T S → mass z (g.cut S) = 1 →
        mass (fun e => -d e) (g.cut S) = 0 := by
      intro S ho hl
      rw [mass, sum_neg_distrib, ← mass, ht _ ho hl, neg_zero]
    obtain ⟨e,he⟩ := hn
    obtain ⟨δ,hδ,hf,hl⟩ := perturb (d := fun e => -d e) hz hd' ht' ⟨e,neg_neg_of_pos he⟩
    exact ⟨δ,hδ,ih _ hf hl⟩
  by_cases hp : ∃ e, d e < 0
  · obtain ⟨δ,hδ,hδ'⟩ := pos hp
    by_cases hn : ∃ e, 0 < d e
    · obtain ⟨ε,hε,hε'⟩ := neg hn
      have hh := add_pos hδ hε
      apply mix (div_pos hε hh) (div_pos hδ hh) _ _ hδ' hε'
      · rw [← add_div,add_comm ε,div_self hh.ne']
      · intro e
        apply le_of_eq
        field_simp
        ring
    · apply PCTSP.EJ.mono _ hδ'
      intro e
      exact add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos hδ.le (not_lt.mp fun h => hn ⟨e,h⟩))
  · have hn : ∃ e, 0 < d e := by
      obtain ⟨e,he⟩ := hne
      exact ⟨e,lt_of_le_of_ne (not_lt.mp fun h => hp ⟨e,h⟩) (Ne.symm he)⟩
    obtain ⟨ε,hε,hε'⟩ := neg hn
    apply PCTSP.EJ.mono _ hε'
    intro e
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hε.le
      (neg_nonpos.mpr (not_lt.mp fun h => hp ⟨e,h⟩)))

end Extreme

/-- Eliminate a fractional point by walking in the kernel of its tight
singleton rows. In a bounded direction both endpoints are mixed, and in
an unbounded direction one endpoint already dominates the original point. -/
theorem extreme_step {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Graph V E} {T : Finset V}
    (hs : ∀ z : E → ℚ, Feas g T z → ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      oddCut T S → mass z (g.cut S) = 1 → Dist g T z)
    (z : E → ℚ) (hz : Feas g T z) : Dist g T z := by
  classical
  suffices hh : ∀ n : ℕ, ∀ w, Feas g T w → slackCount g T w = n → Dist g T w from
    hh _ z hz rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw hcount
    by_contra hn
    have hp : (Extreme.frac w).Nonempty := by
      by_contra h
      exact hn (integral hw fun e he => not_lt.mp fun hlt =>
        h ⟨e, Extreme.mem_frac.mpr ⟨he,hlt⟩⟩)
    obtain ⟨d,hne,hd,ht⟩ := Extreme.tight_direction hw hp (hs w hw) hn
    apply hn
    apply Extreme.combine hw _ hne hd ht
    intro w' hf hl
    exact ih _ (by rw [← hcount]; exact hl) w' hf rfl

end PCTSP.EJ
