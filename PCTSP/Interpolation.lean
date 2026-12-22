module

public import PCTSP.Optimize
public import PCTSP.Grid

@[expose] public section

/-!
Scalar part of the one-shot rounding step. Active tolls lie strictly
above threshold. All remaining cuts can be sent to a one-passage
integral endpoint, even if they started above threshold. No disjointness
or laminarity is used in this part.
-/
namespace PCTSP.Interpolation
open Finset Model
variable {V E : Type} [DecidableEq V] [Fintype E]
    {g : Graph V E} {T : Finset V} {U H : Finset (Finset V)} {J : Finset E}
    {l z p : E → ℚ} {w : Finset V → ℚ} {t : ℚ}

def mix (z p : E → ℚ) (t : ℚ) : E → ℚ := fun e => (1-t) * z e + t * p e

def admissible (g : Graph V E) (T : Finset V) (z : E → ℚ) : Prop :=
  (∀ e, 0 ≤ z e ∧ z e ≤ 1) ∧ (∀ S, oddCut T S → 1 ≤ mass z (g.cut S))

def low (g : Graph V E) (U : Finset (Finset V)) (z : E → ℚ) :=
  U.filter fun C => mass z (g.cut C) ≤ 2

def energy (g : Graph V E) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (z : E → ℚ) : ℚ :=
  cost l z + ∑ C ∈ U, w C * max (mass z (g.cut C) - 2) 0

def tariff [DecidableEq E] (g : Graph V E) (l : E → ℚ) (H : Finset (Finset V))
    (w : Finset V → ℚ) (e : E) := l e + Second.load g H w e

omit [Fintype E] in
lemma mass_mix (z p : E → ℚ) (S : Finset E) (t : ℚ) :
    mass (mix z p t) S = (1 - t)*mass z S + t*mass p S := by
  simp [mass,mix,sum_add_distrib,← mul_sum]

lemma cost_mix (l z p : E → ℚ) (t : ℚ) :
    cost l (mix z p t) = (1-t)*cost l z + t*cost l p := by
  unfold cost mix
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

lemma admissible_mix (hz : admissible g T z) (hp : admissible g T p)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : admissible g T (mix z p t) := by
  have ht'' := sub_nonneg.mpr ht'
  constructor
  · intro e
    unfold mix
    exact ⟨add_nonneg (mul_nonneg ht'' (hz.1 e).1) (mul_nonneg ht (hp.1 e).1),
      by linarith only [mul_le_mul_of_nonneg_left (hz.1 e).2 ht'',
        mul_le_mul_of_nonneg_left (hp.1 e).2 ht]⟩
  · intro S h
    rw [mass_mix]
    linarith only [mul_le_mul_of_nonneg_left (hz.2 S h) ht'',
      mul_le_mul_of_nonneg_left (hp.2 S h) ht]

variable [DecidableEq E]

lemma admissible_ind (hj : Join g T J) : admissible g T (ind J) := by
  constructor
  · intro e; unfold ind; split <;> simp
  · intro S h
    rw [mass_ind]
    have he := hj S
    rw [oddCut,Nat.odd_iff] at h
    exact_mod_cast (show 1 ≤ (J ∩ g.cut S).card by omega)

lemma cost_tariff (g : Graph V E) (l : E → ℚ) (H : Finset (Finset V))
    (w : Finset V → ℚ) (z : E → ℚ) :
    cost (tariff g l H w) z =
      cost l z + ∑ C ∈ H, w C * mass z (g.cut C) := by
  rw [← Second.sum_load]
  simp [cost,tariff,add_mul,sum_add_distrib]

/-- At every time until the first active cut reaches two, the energy does
not increase from its initial value. -/
theorem descent (hs : H ⊆ U) (hw : ∀ C ∈ U, 0 ≤ w C)
    (onC : ∀ C ∈ H, 2 < mass z (g.cut C))
    (offC : ∀ C ∈ U, C ∉ H → mass p (g.cut C) ≤ 2)
    (cheap : cost (tariff g l H w) p ≤ cost (tariff g l H w) z)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (safe : ∀ C ∈ H, 2 ≤ mass (mix z p t) (g.cut C)) :
    energy g l U w (mix z p t) ≤ energy g l U w z := by
  have d : cost (tariff g l H w) (mix z p t) ≤ cost (tariff g l H w) z := by
    rw [cost_mix]
    linarith only [mul_le_mul_of_nonneg_left cheap ht]
  rw [cost_tariff,cost_tariff] at d
  let f := fun C => w C * mass (mix z p t) (g.cut C)
  let h := fun C => w C * mass z (g.cut C)
  have he : (∑ C ∈ U, w C * max (mass (mix z p t) (g.cut C) - 2) 0) +
      (∑ C ∈ H, h C) ≤
      (∑ C ∈ U, w C * max (mass z (g.cut C) - 2) 0) + (∑ C ∈ H, f C) := by
    have hu : U.filter (· ∈ H) = H := by ext; simp; exact fun h => hs h
    conv_lhs => rhs; rw [← hu,sum_filter]
    conv_rhs => rhs; rw [← hu,sum_filter]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro C hc
    by_cases hC : C ∈ H
    · simp only [hC,ite_true,f,h,max_eq_left (sub_nonneg.mpr (safe C hC)),
        max_eq_left (sub_nonneg.mpr (onC C hC).le)]
      exact le_of_eq (by ring)
    rw [ite_eq_right hC, ite_eq_right hC, add_zero, add_zero]
    apply mul_le_mul_of_nonneg_left _ (hw C hc)
    rw [mass_mix]
    refine max_le ?_ (le_max_right _ _)
    have h1 := mul_le_mul_of_nonneg_left (offC C hc hC) ht
    have h2 := mul_le_mul_of_nonneg_left
      (le_max_left (mass z (g.cut C) - 2) 0) (sub_nonneg.mpr ht')
    have h3 := mul_nonneg ht (le_max_right (mass z (g.cut C) - 2) 0)
    linarith only [h1,h2,h3]
  unfold f h at he
  unfold energy
  linarith only [he,d]


omit [DecidableEq E] in
lemma boundary_iff {C : Finset V} (h : 2 < mass z (g.cut C))
    (h' : mass p (g.cut C) < 2) :
    2 ≤ mass (mix z p t) (g.cut C) ↔
      t ≤ (mass z (g.cut C) - 2) / (mass z (g.cut C) - mass p (g.cut C)) := by
  rw [mass_mix, le_div_iff₀ (by linarith : 0 < mass z (g.cut C) - mass p (g.cut C))]
  constructor <;> intro hh <;> linarith only [hh]

omit [DecidableEq E] in
lemma low_mono (onC : ∀ C ∈ H, 2 < mass z (g.cut C))
    (offC : ∀ C ∈ U, C ∉ H → mass p (g.cut C) ≤ 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : low g U z ⊆ low g U (mix z p t) := by
  intro C hC
  obtain ⟨h,h'⟩ := mem_filter.mp hC
  have hn := offC C h (fun f => not_lt_of_ge h' (onC C f))
  refine mem_filter.mpr ⟨h,?_⟩
  rw [mass_mix]
  linarith only [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr ht'),
                  mul_le_mul_of_nonneg_left hn ht]

omit [DecidableEq E] in
/-- Reach the given endpoint, or stop when an extra cut reaches threshold.
The only strict increase required is that of the number of cuts at or below two. -/
theorem first_event (hs : H ⊆ U) (onC : ∀ C ∈ H, 2 < mass z (g.cut C))
    (offC : ∀ C ∈ U, C ∉ H → mass p (g.cut C) ≤ 2) :
    ∃ t : ℚ, 0 < t ∧ t ≤ 1 ∧ (∀ C ∈ H, 2 ≤ mass (mix z p t) (g.cut C)) ∧
      (t = 1 ∨ (low g U z ⊂ low g U (mix z p t) ∧
        ∃ C ∈ H, mass p (g.cut C) < 2 ∧ mass (mix z p t) (g.cut C) = 2)) := by
  let L := H.filter fun C => mass p (g.cut C) < 2
  by_cases hn : L.Nonempty
  · let step := fun C => (mass z (g.cut C) - 2) / (mass z (g.cut C) - mass p (g.cut C))
    obtain ⟨A,hA,hmin⟩ := L.exists_min_image step hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hA
    have hc := onC A ha
    have hd : 0 < mass z (g.cut A) - mass p (g.cut A) := by linarith
    have ht : 0 < step A := div_pos (sub_pos.mpr hc) hd
    have ht' : step A ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    have hbind : mass (mix z p (step A)) (g.cut A) = 2 := by
      rw [mass_mix]
      have he : step A * (mass z (g.cut A) - mass p (g.cut A)) =
          mass z (g.cut A) - 2 := div_mul_cancel₀ _ (ne_of_gt hd)
      linarith only [he]
    refine ⟨step A,ht,ht',?_,.inr ⟨⟨low_mono onC offC ht.le ht',?_⟩,A,ha,hb,hbind⟩⟩
    · intro C hC
      by_cases hp : mass p (g.cut C) < 2
      · exact (boundary_iff (onC C hC) hp).mpr (hmin C (mem_filter.mpr ⟨hC,hp⟩))
      · rw [mass_mix]
        linarith only [mul_le_mul_of_nonneg_left (onC C hC).le (sub_nonneg.mpr ht'),
          mul_le_mul_of_nonneg_left (not_lt.mp hp) ht.le]
    · intro hsub
      have ha' : A ∈ low g U (mix z p (step A)) := mem_filter.mpr ⟨hs ha,hbind.le⟩
      exact not_lt_of_ge (mem_filter.mp (hsub ha')).2 hc
  · refine ⟨1,by norm_num,le_rfl,?_,.inl rfl⟩
    intro C hC
    have h : 2 ≤ mass p (g.cut C) :=
      not_lt.mp fun hp => hn ⟨C,mem_filter.mpr ⟨hC,hp⟩⟩
    simpa [mass_mix] using h

/-- Admissible directions for the line search. The matching construction
supplies a direction; the analysis here only needs these inequalities. -/
def direction (g : Graph V E) (T : Finset V) (l : E → ℚ) (U H : Finset (Finset V))
    (w : Finset V → ℚ) (z : E → ℚ) (J : Finset E) : Prop :=
  Join g T J ∧ H ⊆ U ∧
  (∀ C ∈ H, 2 < mass z (g.cut C)) ∧
  (∀ C ∈ U, C ∉ H → mass (ind J) (g.cut C) ≤ 2) ∧
  cost (tariff g l H w) (ind J) ≤ cost (tariff g l H w) z

theorem progresses (hw : ∀ C ∈ U, 0 ≤ w C)
    (hz : admissible g T z) (h : direction g T l U H w z J) :
    score g l U w J ≤ energy g l U w z ∨
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧
      admissible g T (mix z (ind J) t) ∧
      low g U z ⊂ low g U (mix z (ind J) t) ∧
      energy g l U w (mix z (ind J) t) ≤ energy g l U w z ∧
      ∃ C ∈ H, mass (ind J) (g.cut C) < 2 ∧ mass (mix z (ind J) t) (g.cut C) = 2 := by
  obtain ⟨hj,hs,h1,h2,h3⟩ := h
  obtain ⟨t,ht,ht',safe,hp⟩ := first_event hs h1 h2
  have hd := descent hs hw h1 h2 h3 ht.le ht' safe
  rcases ht'.eq_or_lt with he|hl
  · subst t
    left
    have hmix : mix z (ind J) 1 = ind J := by ext; simp [mix]
    rw [hmix] at hd
    exact hd
  · exact .inr ⟨t,ht,hl,admissible_mix hz (admissible_ind hj) ht.le ht',
      (hp.resolve_left hl.ne).1,hd,(hp.resolve_left hl.ne).2⟩

open Growth

/-- A common denominator grows by a factor at most |E| at an interior
step. The algebra does not even need parity of the stopping cut. -/
theorem denominator {D : ℕ} (hD : 0 < D) (hz : admissible g T z)
    (hgrid : ∀ e, Grid D (z e)) {C : Finset V}
    (hi : 2 < mass z (g.cut C)) (hlo : mass (ind J) (g.cut C) < 2)
    (he : mass (mix z (ind J) t) (g.cut C) = 2) :
    ∃ B : ℕ, 0 < B ∧ B ≤ Fintype.card E * D ∧
       ∀ e, Grid B (mix z (ind J) t e) := by
  let k := (J ∩ g.cut C).card
  let d := mass z (g.cut C)
  rw [mass_ind] at hlo
  change (k : ℚ) < 2 at hlo
  rw [mass_mix,mass_ind] at he
  change (1-t) * d + t * (k : ℚ) = 2 at he
  change 2 < d at hi
  have dk : Grid D ((k : ℚ)) := ⟨(k : ℤ)*D,by simp⟩
  have dd : Grid D d := Grid.sum _ z hgrid
  obtain ⟨b,hb⟩ := dd.sub dk
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hb' : (0 : ℚ) < (b : ℚ) := hb ▸ mul_pos (sub_pos.mpr (hlo.trans hi)) hD'
  have hb'' : 0 ≤ b := by exact_mod_cast hb'.le
  let B := b.toNat
  have hB : (B : ℚ) = (d-k)*D := by
    rw [hb]
    have h : (B : ℤ) = b := Int.toNat_of_nonneg hb''
    exact_mod_cast h
  refine ⟨B,?_,?_,?_⟩
  · have h : (0 : ℚ) < B := by rw [hB,hb]; exact hb'
    exact_mod_cast h
  · have hy : d ≤ (Fintype.card E : ℚ) := by
      calc
        d ≤ ∑ _e ∈ g.cut C, (1 : ℚ) := sum_le_sum fun e _ => (hz.1 e).2
        _ ≤ _ := by simpa using
          (Nat.cast_le (α := ℚ)).mpr (card_le_univ (g.cut C))
    have hr : (B : ℚ) ≤ Fintype.card E * (D : ℚ) := by
      rw [hB]
      exact mul_le_mul_of_nonneg_right ((sub_le_self _ (Nat.cast_nonneg _)).trans hy) hD'.le
    exact_mod_cast hr
  · intro e
    obtain ⟨m,hm⟩ := hgrid e
    obtain ⟨a,ha⟩ : ∃ a : ℤ, ind J e = (a : ℚ) := by
      unfold ind
      split
      · exact ⟨1,by simp⟩
      · exact ⟨0,by simp⟩
    refine ⟨a * B + (2 - (k : ℤ)) * (m - a * D),?_⟩
    unfold mix
    push_cast
    rw [ha,hB,← hm]
    linear_combination ((z e - (a : ℚ)) * D) * he

/-- A complete run under a supplied direction rule, counting each call
including the final one. -/
inductive Execution (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) : (E → ℚ) → ℕ → Finset E → Prop
  | finish {z : E → ℚ} {H : Finset (Finset V)} {J : Finset E} (dir : direction g T l U H w z J)
      (paid : score g l U w J ≤ energy g l U w z) :
      Execution g T l U w z 1 J
  | step {z : E → ℚ} {H : Finset (Finset V)} {J : Finset E} {t : ℚ} {n : ℕ} {G : Finset E} (dir : direction g T l U H w z J)
      (time : 0 < t ∧ t < 1)
      (active : ∃ C ∈ H, mass (ind J) (g.cut C) < 2 ∧ mass (mix z (ind J) t) (g.cut C) = 2)
      (feas : admissible g T (mix z (ind J) t))
      (progress : low g U z ⊂ low g U (mix z (ind J) t))
      (paid : energy g l U w (mix z (ind J) t) ≤ energy g l U w z)
      (rest : Execution g T l U w (mix z (ind J) t) n G) :
      Execution g T l U w z (n+1) G

theorem execute (hw : ∀ C ∈ U, 0 ≤ w C)
    (rule : ∀ u, admissible g T u → ∃ H J, direction g T l U H w u J)
    (hz : admissible g T z) : ∃ n J, Execution g T l U w z n J := by
  suffices hh : ∀ k : ℕ, ∀ u, admissible g T u → U.card - (low g U u).card = k →
      ∃ n J, Execution g T l U w u n J from hh _ z hz rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu eq
    obtain ⟨H,J,dir⟩ := rule u hu
    rcases progresses hw hu dir with hj|⟨t,ht,ht',hfeas,hinc,hcost,hbind⟩
    · exact ⟨1,J,.finish dir hj⟩
    have hlt : U.card - (low g U (mix u (ind J) t)).card < k := by
      have hh := card_lt_card hinc
      have hh' : (low g U (mix u (ind J) t)).card ≤ U.card := card_filter_le _ _
      omega
    obtain ⟨n,G,hr⟩ := ih _ hlt _ hfeas rfl
    exact ⟨n+1,G,.step dir ⟨ht,ht'⟩ hbind hfeas hinc hcost hr⟩

theorem Execution.guarantee {n : ℕ} (h : Execution g T l U w z n J) :
    Join g T J ∧ score g l U w J ≤ energy g l U w z ∧
    n + (low g U z).card ≤ U.card + 1 := by
  induction h with
  | @finish z H J dir paid =>
    have hh : (low g U z).card ≤ U.card := card_filter_le _ _
    exact ⟨dir.1,paid,by omega⟩
  | step dir _ _ _ progress paid _ ih =>
    have hh := card_lt_card progress
    exact ⟨ih.1,ih.2.1.trans paid,by have := ih.2.2; omega⟩

theorem round (hw : ∀ C ∈ U, 0 ≤ w C)
    (rule : ∀ u, admissible g T u → ∃ H J, direction g T l U H w u J)
    (hz : admissible g T z) :
    ∃ n J, Execution g T l U w z n J ∧ Join g T J ∧
      score g l U w J ≤ energy g l U w z ∧ n ≤ U.card + 1 := by
  obtain ⟨n,J,ex⟩ := execute hw rule hz
  obtain ⟨h1,h2,h3⟩ := ex.guarantee
  exact ⟨n,J,ex,h1,h2,by omega⟩

end PCTSP.Interpolation
