module

public import PCTSP.TwinRound

@[expose] public section

/-! Section 6, exact scalar step and cumulative denominator bound.
The earlier Execution proof gives a valid line-search certificate. We
make the parity-based stopping formula of Algorithm 2 explicit here,
and derive a common denominator bound at any intermediate state. -/
namespace PCTSP.DiscountedV6
open Finset Model Interpolation Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {T : Finset V} {U H : Finset (Finset V)} {J : Finset E}
    {l z : E → ℚ} {w : Finset V → ℚ}

theorem even_endpoint (hj : Join g T J) {C : Finset V} (hC : Disjoint T C) :
    mass (ind J) (g.cut C) < 2 ↔ mass (ind J) (g.cut C) = 0 := by
  rw [mass_ind]
  have h := hj C
  rw [disjoint_iff_inter_eq_empty.mp hC,card_empty] at h
  have he : (J ∩ g.cut C).card % 2 = 0 := h
  constructor
  · intro hn
    have hh : (J ∩ g.cut C).card < 2 := by exact_mod_cast hn
    exact_mod_cast (show (J ∩ g.cut C).card = 0 by omega)
  · intro hzero
    rw [hzero]
    norm_num


/-- Every unfinished step binds a heavy region on which the integral
direction has no crossing. In this case the interpolation time equals
the expression used in the paper. -/
theorem event_formula (hj : Join g T J) {C : Finset V} (hC : Disjoint T C)
    (hi : 2 < mass z (g.cut C)) (hlo : mass (ind J) (g.cut C) < 2)
    {t : ℚ} (he : mass (mix z (ind J) t) (g.cut C) = 2) :
    mass (ind J) (g.cut C) = 0 ∧ t = 1 - 2 / mass z (g.cut C) := by
  have hzero := (even_endpoint hj hC).mp hlo
  refine ⟨hzero,?_⟩
  rw [mass_mix,hzero,mul_zero,add_zero] at he
  have hd : 0 < mass z (g.cut C) := by linarith
  have hh : (1 - t) = 2 / mass z (g.cut C) := (eq_div_iff (ne_of_gt hd)).mpr he
  linarith

/-- The finite list of candidate stopping times in Algorithm 2. -/
def candidateTimes (g : Graph V E) (U : Finset (Finset V)) (z : E → ℚ)
    (J : Finset E) : Finset ℚ :=
  insert 1 ((U.filter fun C => 2 < mass z (g.cut C) ∧ mass (ind J) (g.cut C) = 0).image
    fun C => 1 - 2 / mass z (g.cut C))

def stopTime (g : Graph V E) (U : Finset (Finset V)) (z : E → ℚ)
    (J : Finset E) : ℚ := (candidateTimes g U z J).min' ⟨1, mem_insert_self _ _⟩

theorem stopTime_pos : 0 < stopTime g U z J := by
  have hh : stopTime g U z J ∈ candidateTimes g U z J := Finset.min'_mem _ _
  rcases mem_insert.mp hh with h|h
  · rw [h]; norm_num
  · obtain ⟨C,hC,he⟩ := mem_image.mp h
    have hc := (mem_filter.mp hC).2.1
    have hd : 0 < mass z (g.cut C) := by linarith
    have hs : 2 / mass z (g.cut C) < 1 := (div_lt_iff₀ hd).mpr (by simpa using hc)
    rw [← he]
    linarith

theorem stopTime_le_one : stopTime g U z J ≤ 1 :=
  Finset.min'_le _ _ (mem_insert_self _ _)

theorem stopTime_safe (hj : Join g T J) (ht : ∀ C ∈ U, Disjoint T C)
    (C : Finset V) (hC : C ∈ U) (hi : 2 < mass z (g.cut C)) :
    2 ≤ mass (mix z (ind J) (stopTime g U z J)) (g.cut C) := by
  by_cases hk : mass (ind J) (g.cut C) < 2
  · have hzero := (even_endpoint hj (ht C hC)).mp hk
    have hmem : 1 - 2 / mass z (g.cut C) ∈ candidateTimes g U z J :=
      mem_insert_of_mem (mem_image.mpr ⟨C,mem_filter.mpr ⟨hC,hi,hzero⟩,rfl⟩)
    have hmin : stopTime g U z J ≤ 1 - 2 / mass z (g.cut C) :=
      Finset.min'_le _ _ hmem
    have hd : 0 < mass z (g.cut C) := by linarith
    have hb : 2 / mass z (g.cut C) ≤ 1 - stopTime g U z J := by linarith only [hmin]
    have h := (div_le_iff₀ hd).mp hb
    rw [mass_mix,hzero,mul_zero,add_zero]
    exact h
  · rw [mass_mix]
    linarith only [mul_le_mul_of_nonneg_left hi.le (sub_nonneg.mpr (stopTime_le_one (g := g) (U := U) (z := z) (J := J))),
      mul_le_mul_of_nonneg_left (not_lt.mp hk) (stopTime_pos (g := g) (U := U) (z := z) (J := J)).le]

/-- At every proper stop, an actual new heavy region reaches two. -/
theorem stopTime_event (h : stopTime g U z J < 1) :
    ∃ C ∈ U, 2 < mass z (g.cut C) ∧ mass (ind J) (g.cut C) = 0 ∧
      mass (mix z (ind J) (stopTime g U z J)) (g.cut C) = 2 := by
  have hh : stopTime g U z J ∈ candidateTimes g U z J := Finset.min'_mem _ _
  obtain ⟨C,hm,he⟩ := mem_image.mp ((mem_insert.mp hh).resolve_left h.ne)
  obtain ⟨hC,hi,hzero⟩ := mem_filter.mp hm
  refine ⟨C,hC,hi,hzero,?_⟩
  rw [← he,mass_mix,hzero,mul_zero,add_zero]
  have hd : mass z (g.cut C) ≠ 0 := by linarith
  have hd' : (2 / mass z (g.cut C)) * mass z (g.cut C) = 2 :=
    div_mul_cancel₀ _ hd
  linarith only [hd']

/-- The exact stop in the current manuscript preserves feasibility and
objective value, and each proper step strictly expands the light set. -/
theorem stopTime_guarantee (dir : direction g T l U H w z J)
    (hz : admissible g T z) (ht : ∀ C ∈ U, Disjoint T C)
    (hw : ∀ C ∈ U, 0 ≤ w C) :
    let t := stopTime g U z J
    0 < t ∧ t ≤ 1 ∧ admissible g T (mix z (ind J) t) ∧
      energy g l U w (mix z (ind J) t) ≤ energy g l U w z ∧
      (t = 1 ∨ low g U z ⊂ low g U (mix z (ind J) t)) := by
  obtain ⟨hj,hu,onC,offC,cheap⟩ := dir
  have hp := stopTime_pos (g := g) (U := U) (z := z) (J := J)
  have hl := stopTime_le_one (g := g) (U := U) (z := z) (J := J)
  refine ⟨hp,hl, admissible_mix hz (admissible_ind hj) hp.le hl,
    descent hu hw onC offC cheap hp.le hl (fun C hC => stopTime_safe hj ht C (hu hC) (onC C hC)),?_⟩
  rcases hl.eq_or_lt with he|hl'
  · exact .inl he
  · obtain ⟨C,hC,hi,_,hbind⟩ := stopTime_event hl'
    refine .inr ⟨low_mono onC offC hp.le hl,?_⟩
    intro hsub
    have hm : C ∈ low g U (mix z (ind J) (stopTime g U z J)) :=
      mem_filter.mpr ⟨hC,hbind.le⟩
    exact (not_le_of_gt hi) (mem_filter.mp (hsub hm)).2

/-- Each prefix records successive proper interpolation steps (it may
end at any current fractional vector, before the final join step). -/
inductive Prefix (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) : (E → ℚ) → ℕ → (E → ℚ) → Prop
  | nil {z : E → ℚ} : Prefix g T l U w z 0 z
  | cons {z : E → ℚ} {H : Finset (Finset V)} {J : Finset E} {t : ℚ} {n : ℕ} {p : E → ℚ} (dir : direction g T l U H w z J)
      (active : ∃ C ∈ H, mass (ind J) (g.cut C) < 2 ∧ mass (mix z (ind J) t) (g.cut C) = 2)
      (feas : admissible g T (mix z (ind J) t))
      (rest : Prefix g T l U w (mix z (ind J) t) n p) :
      Prefix g T l U w z (n+1) p

/-- Common denominator at any intermediate state after n proper steps.
In particular its logarithmic growth is linear in n. -/
theorem prefix_grid {n : ℕ} {p : E → ℚ} (h : Prefix g T l U w z n p)
    (hz : admissible g T z) {D : ℕ} (hD : 0 < D) (hgrid : ∀ e, Grid D (z e)) :
    ∃ B : ℕ, 0 < B ∧ B ≤ (max 1 (Fintype.card E))^n * D ∧
      ∀ e, Grid B (p e) := by
  induction h generalizing D with
  | nil => exact ⟨D,hD,by simp,hgrid⟩
  | @cons z H J t n p dir active feas rest ih =>
    obtain ⟨C,hC,hlo,he⟩ := active
    obtain ⟨B,hB,hBD,hBg⟩ := denominator hD hz hgrid (dir.2.2.1 C hC) hlo he
    obtain ⟨A,hA,hAB,hAg⟩ := ih feas hB hBg
    refine ⟨A,hA,?_,hAg⟩
    calc
      A ≤ (max 1 (Fintype.card E))^n * B := hAB
      _ ≤ (max 1 (Fintype.card E))^n * (Fintype.card E * D) :=
        Nat.mul_le_mul_left _ hBD
      _ ≤ (max 1 (Fintype.card E))^n * ((max 1 (Fintype.card E)) * D) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_max_right _ _))
      _ = _ := by rw [pow_succ,mul_assoc]

/-- The paper's directions can be chosen to be forests: pruning a
direction keeps it valid for the same tolls. -/
theorem prune_direction (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (dir : direction g T l U H w z J) :
    ∃ Q, direction g T l U H w z Q ∧ Model.Minimal g T Q := by
  obtain ⟨hj,hu,onC,offC,cheap⟩ := dir
  obtain ⟨Q,hsub,hq,hmin⟩ := TwinStep.cycle_prune hj
  refine ⟨Q,⟨hq,hu,onC,?_,?_⟩,hmin⟩
  · intro C hC hH
    apply le_trans _ (offC C hC hH)
    rw [mass_ind,mass_ind]
    exact_mod_cast card_le_card (inter_subset_inter hsub (Subset.refl (g.cut C)))
  · apply le_trans _ cheap
    rw [cost_ind,cost_ind]
    exact sum_le_sum_of_subset_of_nonneg hsub
      (fun e _ _ => TwinStep.tariff_nonneg hu hl hw e)

/-- The regions contained in no maximal light region. -/
def canonicalHeavy [Fintype V] (g : Graph V E) (U : Finset (Finset V)) (z : E → ℚ) :
    Finset (Finset V) :=
  U.filter fun C => ¬ ∃ A ∈ TwinStep.tops (low g U z), C ⊆ A

open TwinStep
open Contraction (FreeInterior Blocks)

/-- The existing two-terminal construction, now exposing its canonical
choice of active regions in the conclusion. -/
theorem canonical_direction_exists [Fintype V]
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) (hz : admissible g T z) :
    ∃ J, direction g T l U (canonicalHeavy g U z) w z J := by
  let L := low g U z
  let B := tops L
  let H := U.filter fun C => ¬ ∃ A ∈ B, C ⊆ A
  let b := tariff g l H w
  change ∃ J, direction g T l U H w z J
  have lu : L ⊆ U := filter_subset _ _
  have bl : B ⊆ L := filter_subset _ _
  have bu := bl.trans lu
  have hu : H ⊆ U := filter_subset _ _
  have hh : ∀ D ∈ H, ∀ A ∈ B, ¬ D ⊆ A :=
    fun D hD A hA h => (mem_filter.mp hD).2 ⟨A,hA,h⟩
  have cover : ∀ C ∈ U \ H, ∃ A ∈ B, C ⊆ A := by
    intro C hc
    obtain ⟨a,n⟩ := mem_sdiff.mp hc
    by_contra hn
    exact n (mem_filter.mpr ⟨a,hn⟩)
  have bu' : B ⊆ U \ H := fun A ha =>
    mem_sdiff.mpr ⟨bu ha,fun h => hh A h A ha (Subset.refl _)⟩
  have hB : Blocks B := tops_disjoint (fun A hA C hC => lam A (lu hA) C (lu hC))
  have bt : ∀ A ∈ B, Disjoint T A := fun A h => ht _ (bu h)
  have hb : ∀ e, 0 ≤ b e := tariff_nonneg hu hl hw
  have hz' : EJ.Feas g T z := ⟨fun e => (hz.1 e).1,hz.2⟩
  have cap : ∀ A ∈ B, mass z ((contract g B).cut {A}) ≤ 2 := by
    intro A ha
    rw [pull_cut,pull_block hB ha]
    exact (mem_filter.mp (bl ha)).2
  obtain ⟨Q,hQ,hcost,hdeg⟩ := Twins.capped B (pull_feas bt hz') cap (tags_disjoint bt) hb
  have free : FreeInterior g (U \ H) b := tariff_free lam hf bu hu hh cover
  have lift := Contraction.lift_of_free
    (fun A hA C hC => lam A (mem_sdiff.mp hA).1 C (mem_sdiff.mp hC).1) free
  obtain ⟨G,hG,hG',hinside⟩ := restore hB bu'
    (fun A ha => ht A (mem_sdiff.mp ha).1) hb lift hQ hdeg
  refine ⟨G,hG,hu,?_,?_,hG'.trans hcost⟩
  · intro C hc
    exact lt_of_not_ge fun h => (mem_filter.mp hc).2 (covered (U := L)
      (mem_filter.mpr ⟨hu hc,h⟩))
  · intro C hc hn
    have hu' := mem_sdiff.mpr ⟨hc,hn⟩
    obtain ⟨A,hA,hCA⟩ := cover C hu'
    exact hinside A hA C hu' hCA

/-- An execution of precisely the scalar line search in the manuscript.
The endpoint is taken only when its stopping time is one, rather than
using the more permissive early exit of the older certificate. -/
inductive ExactExecution [Fintype V] (g : Graph V E) (T : Finset V) (l : E → ℚ)
    (U : Finset (Finset V)) (w : Finset V → ℚ) : (E → ℚ) → ℕ → Finset E → Prop
  | finish {z : E → ℚ} {J : Finset E} (dir : direction g T l U (canonicalHeavy g U z) w z J)
      (forest : Model.Minimal g T J) (time : stopTime g U z J = 1) :
      ExactExecution g T l U w z 1 J
  | step {z : E → ℚ} {J : Finset E} {n : ℕ} {Q : Finset E} (dir : direction g T l U (canonicalHeavy g U z) w z J)
      (forest : Model.Minimal g T J) (time : stopTime g U z J < 1)
      (rest : ExactExecution g T l U w (mix z (ind J) (stopTime g U z J)) n Q) :
      ExactExecution g T l U w z (n+1) Q

theorem exact_execute [Fintype V]
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) (hz : admissible g T z) :
    ∃ n J, ExactExecution g T l U w z n J := by
  suffices hh : ∀ k : ℕ, ∀ u, admissible g T u → U.card - (low g U u).card = k →
      ∃ n J, ExactExecution g T l U w u n J from hh _ z hz rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu eq
    obtain ⟨J,dir⟩ := canonical_direction_exists lam ht hf hl hw hu
    obtain ⟨Q,hdir,hmin⟩ := prune_direction hl hw dir
    obtain ⟨_,hbound,hfeas,_,hprogress⟩ := stopTime_guarantee hdir hu ht hw
    rcases hbound.eq_or_lt with he|hs
    · exact ⟨1,Q,.finish hdir hmin he⟩
    · have hinc := hprogress.resolve_left hs.ne
      have hlt : U.card - (low g U (mix u (ind Q) (stopTime g U u Q))).card < k := by
        have hh := card_lt_card hinc
        have hh' : (low g U (mix u (ind Q) (stopTime g U u Q))).card ≤ U.card := card_filter_le _ _
        omega
      obtain ⟨n,L,hr⟩ := ih _ hlt _ hfeas rfl
      exact ⟨n+1,L,.step hdir hmin hs hr⟩

theorem ExactExecution.guarantee [Fintype V] {n : ℕ} (h : ExactExecution g T l U w z n J)
    (ht : ∀ A ∈ U, Disjoint T A) (hw : ∀ C ∈ U, 0 ≤ w C) (hz : admissible g T z) :
    Join g T J ∧ Model.Minimal g T J ∧ score g l U w J ≤ energy g l U w z ∧
      n + (low g U z).card ≤ U.card + 1 := by
  induction h with
  | @finish z J dir forest time =>
    obtain ⟨_,_,_,hcost,_⟩ := stopTime_guarantee dir hz ht hw
    have hmix : mix z (ind J) 1 = ind J := by ext; simp [mix]
    rw [time,hmix] at hcost
    have hh : (low g U z).card ≤ U.card := card_filter_le _ _
    exact ⟨dir.1,forest,hcost,by omega⟩
  | @step z J n Q dir forest time rest ih =>
    obtain ⟨_,_,hfeas,hcost,hprogress⟩ := stopTime_guarantee dir hz ht hw
    have hinc := card_lt_card (hprogress.resolve_left time.ne)
    obtain ⟨hj,hm,hs,hb⟩ := ih hfeas
    exact ⟨hj,hm,hs.trans hcost,by omega⟩

/-- Rational input rounding, with exactly the manuscript's stopping
rule, forest directions and at most |U|+1 direction calls. -/
theorem exact_rounding [Fintype V]
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) (hz : EJ.Feas g T z) :
    ∃ n J, ExactExecution g T l U w (TwinStep.clip z) n J ∧ Join g T J ∧
      Model.Minimal g T J ∧ score g l U w J ≤ energy g l U w z ∧ n ≤ U.card + 1 := by
  have hc := TwinStep.clip_admissible hz
  obtain ⟨n,J,he⟩ := exact_execute lam ht hf hl hw hc
  obtain ⟨hj,hm,hcost,hb⟩ := he.guarantee ht hw hc
  exact ⟨n,J,he,hj,hm,hcost.trans (TwinStep.clip_energy _ _ hl hw),by omega⟩

/-- A prefix of the paper's exact loop: n proper steps from z to p.
The final return step is not a proper step. -/
inductive ExactPrefix [Fintype V] (g : Graph V E) (T : Finset V) (l : E → ℚ)
    (U : Finset (Finset V)) (w : Finset V → ℚ) : (E → ℚ) → ℕ → (E → ℚ) → Prop
  | nil {z : E → ℚ} : ExactPrefix g T l U w z 0 z
  | cons {z : E → ℚ} {J : Finset E} {n : ℕ} {p : E → ℚ} (dir : direction g T l U (canonicalHeavy g U z) w z J)
      (forest : Model.Minimal g T J) (time : stopTime g U z J < 1)
      (rest : ExactPrefix g T l U w (mix z (ind J) (stopTime g U z J)) n p) :
      ExactPrefix g T l U w z (n+1) p

theorem ExactPrefix.guarantee [Fintype V] {n : ℕ} {p : E → ℚ}
    (h : ExactPrefix g T l U w z n p) (ht : ∀ A ∈ U, Disjoint T A)
    (hw : ∀ C ∈ U, 0 ≤ w C) (hz : admissible g T z) :
    Prefix g T l U w z n p ∧ admissible g T p ∧
      energy g l U w p ≤ energy g l U w z ∧
      n + (low g U z).card ≤ (low g U p).card := by
  induction h with
  | nil => exact ⟨.nil,hz,le_rfl,by omega⟩
  | @cons z J n p dir forest time rest ih =>
    obtain ⟨_,_,hfeas,hcost,hprogress⟩ := stopTime_guarantee dir hz ht hw
    have hinc := card_lt_card (hprogress.resolve_left time.ne)
    obtain ⟨hp,hpfeas,hpcost,hcount⟩ := ih hfeas
    obtain ⟨C,hC,hi,hzero,hbind⟩ := stopTime_event time
    have hc : C ∈ U \ low g U z :=
      mem_sdiff.mpr ⟨hC,fun h => (not_le_of_gt hi) (mem_filter.mp h).2⟩
    have hlt : mass (ind J) (g.cut C) < 2 := by rw [hzero]; norm_num
    have he := TwinStep.all_heavy hw dir
    exact ⟨.cons he ⟨C,hc,hlt,hbind⟩ hfeas hp,hpfeas,hpcost.trans hcost,by omega⟩

/-- At every intermediate point of the exact manuscript algorithm,
all coordinates have bounded nonnegative integer numerators under one
common denominator. No bound on intermediate fraction sizes is assumed. -/
theorem ExactPrefix.arithmetic [Fintype V] {n : ℕ} {p : E → ℚ}
    (h : ExactPrefix g T l U w z n p) (ht : ∀ A ∈ U, Disjoint T A)
    (hw : ∀ C ∈ U, 0 ≤ w C) (hz : admissible g T z)
    {D : ℕ} (hD : 0 < D) (hgrid : ∀ e, Grid D (z e)) :
    ∃ B : ℕ, 0 < B ∧ B ≤ (max 1 (Fintype.card E))^U.card * D ∧
      ∀ e, ∃ k : ℤ, 0 ≤ k ∧ k ≤ B ∧ p e * B = k := by
  obtain ⟨hprefix,hp,_,hc⟩ := h.guarantee ht hw hz
  obtain ⟨B,hB,hBD,hBg⟩ := prefix_grid hprefix hz hD hgrid
  have hn : n ≤ U.card := by
    have hh : (low g U p).card ≤ U.card := card_filter_le _ _
    omega
  have hbase : 1 ≤ max 1 (Fintype.card E) := le_max_left _ _
  have hpowers : (max 1 (Fintype.card E))^n ≤ (max 1 (Fintype.card E))^U.card :=
    Nat.pow_le_pow_right (by omega) hn
  refine ⟨B,hB,hBD.trans (Nat.mul_le_mul_right _ hpowers),fun e => ?_⟩
  have hhi : p e ≤ (1 : ℕ) := by simpa using (hp.1 e).2
  simpa using (hBg e).encode (hp.1 e).1 hhi

end PCTSP.DiscountedV6
