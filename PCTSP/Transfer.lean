module

public import PCTSP.Basic

@[expose] public section

/-!
# Section 7: strict transfer

The reduction uses the same heights in two candidate bounds. In particular,
the first candidate may visit *any* core: no comparison of the cores obtained
with different budgets is needed. The ordinary TSP estimate on the high set
is an input to the reduction.
-/

namespace PCTSP.Transfer

/-- The fraction of a vertex penalty spent in the first growth. -/
def rho (h : ℚ) : ℚ := (4 - h) / (8 * (2 - h))

/-- The saving per unit of penalty. -/
def bonus (h : ℚ) : ℚ := (1 - h)^2 / (1 + (1 - h))

theorem rho_nonneg {h : ℚ} (hh : h ≤ 1) : 0 ≤ rho h := by
  apply div_nonneg
  · linarith
  · linarith

theorem rho_le {h : ℚ} (hh : h ≤ 1) : rho h ≤ 3/8 := by
  unfold rho
  exact (div_le_iff₀ (by linarith : 0 < 8 * (2 - h))).mpr (by linarith)

theorem bonus_nonneg {h : ℚ} (hh : h ≤ 1) : 0 ≤ bonus h :=
  div_nonneg (sq_nonneg _) (by linarith)

theorem balance {h : ℚ} (hh : h ≤ 1) (p : ℚ) :
    4 * (1 - h) * (rho h * p) = 3/2 * ((1 - h) * p) - bonus h * p ∧
    (1 - h/4) * p - 2 * h * (rho h * p) = 3/2 * ((1 - h) * p) - bonus h * p := by
  have h2 : 0 < 2 - h := by linarith
  unfold rho bonus
  rw [show 1 + (1 - h) = 2 - h by ring]
  constructor <;> field_simp <;> ring

/-- Pointwise payment for every vertex below the threshold. -/
theorem full_penalty {h η p : ℚ} (hη : 0 < η) (hmiss : h ≤ 1 - η) (hp : 0 ≤ p) :
    p ≤ (1 + η) / η^2 * (bonus h * p) := by
  let g := 1 - h
  have hg : η ≤ g := by dsimp [g]; linarith
  have hg0 : 0 < g := lt_of_lt_of_le hη hg
  have hpol : 0 ≤ (g - η) * (g + η + g*η) :=
    mul_nonneg (sub_nonneg.mpr hg) (by positivity)
  have hc : 1 ≤ (1 + η) / η^2 * bonus h := by
    change 1 ≤ (1 + η) / η^2 * (g^2 / (1 + g))
    rw [div_mul_div_comm]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hpol]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left hp hc

section Costs

variable {V : Type} [Fintype V]

def penalty (y π : V → ℚ) : ℚ := ∑ v, (1 - y v) * π v

def saving (y π : V → ℚ) : ℚ := ∑ v, bonus (y v) * π v

def missedBound (η : ℚ) (y π : V → ℚ) : ℚ :=
  ∑ v, if 1 - η ≤ y v then 0 else π v

theorem penalty_nonneg {y π : V → ℚ} (hy : ∀ v, y v ≤ 1) (hp : ∀ v, 0 ≤ π v) :
    0 ≤ penalty y π :=
  Finset.sum_nonneg fun v _ => mul_nonneg (sub_nonneg.mpr (hy v)) (hp v)

theorem saving_nonneg {y π : V → ℚ} (hy : ∀ v, y v ≤ 1) (hp : ∀ v, 0 ≤ π v) :
    0 ≤ saving y π :=
  Finset.sum_nonneg fun v _ => mul_nonneg (bonus_nonneg (hy v)) (hp v)

theorem missed_le {η : ℚ} (y π : V → ℚ) (hη : 0 < η)
    (hy : ∀ v, y v ≤ 1) (hp : ∀ v, 0 ≤ π v) :
    missedBound η y π ≤ (1 + η) / η^2 * saving y π := by
  unfold missedBound saving
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  split
  · exact mul_nonneg (by positivity) (mul_nonneg (bonus_nonneg (hy v)) (hp v))
  · rename_i h
    exact full_penalty hη (not_le.mp h).le (hp v)

variable [DecidableEq V]

/-- The combined penalty coefficient from Lemmas 2.1 and 2.2, times the penalty. -/
def charge (K : Finset V) (y π : V → ℚ) (v : V) : ℚ :=
  if v ∈ K then 4 * (1 - y v) * (rho (y v) * π v)
  else (1 - y v/4) * π v - 2 * y v * (rho (y v) * π v)

omit [Fintype V] in
theorem charge_eq (K : Finset V) (y π : V → ℚ) (v : V) (hy : y v ≤ 1) :
    charge K y π v = 3/2 * ((1 - y v) * π v) - bonus (y v) * π v := by
  unfold charge
  split
  · exact (balance hy (π v)).1
  · exact (balance hy (π v)).2

/-- The identity underlying (16); it holds for every choice of core. -/
theorem first_estimate (L : ℚ) (K : Finset V) (y π : V → ℚ) (hy : ∀ v, y v ≤ 1) :
    3/2 * L + ∑ v, charge K y π v = 3/2 * (L + penalty y π) - saving y π := by
  unfold penalty saving
  simp_rw [fun v => charge_eq K y π v (hy v)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end Costs

theorem scale_pos {ε : ℚ} (he : ε ≤ 1/2) : 0 < 1 - ε/3 := by linarith

/-- The cost inequality after scaling edges by the high-set threshold. -/
theorem length_le {ε L : ℚ} (he : ε ≤ 1/2) (hL : 0 ≤ L) :
    (3/2 - ε) * (L / (1 - ε/3)) ≤ (3/2 - ε/2) * L := by
  rw [← mul_div_assoc, mul_comm (3/2 - ε) L, mul_div_assoc, mul_comm L]
  apply mul_le_mul_of_nonneg_right _ hL
  rw [div_le_iff₀ (scale_pos he)]
  nlinarith [sq_nonneg ε]

/-- The cost comparison (17) after applying the ordinary-TSP input. -/
theorem second_estimate {V : Type} [Fintype V] {ε L : ℚ} (y π : V → ℚ)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hL : 0 ≤ L)
    (hy : ∀ v, y v ≤ 1) (hp : ∀ v, 0 ≤ π v) :
    (3/2 - ε) * (L / (1 - ε/3)) + missedBound (ε/3) y π ≤
      (3/2 - ε/2) * L + (1 + ε/3) / (ε/3)^2 * saving y π :=
  add_le_add (length_le he' hL) (missed_le y π (by positivity) hy hp)


/-- The mixture is for the analysis only; the algorithm returns the lower cost. -/
theorem cheaper_bound {ε L P Δ A B : ℚ}
    (he : 0 < ε) (he' : ε ≤ 1/2) (hP : 0 ≤ P) (hΔ : 0 ≤ Δ)
    (hA : A ≤ 3/2 * (L + P) - Δ)
    (hB : B ≤ (3/2 - ε/2) * L + (1 + ε/3) / (ε/3)^2 * Δ) :
    min A B ≤ (3/2 - ε^3/24) * (L + P) := by
  let θ := ε^2 / 12
  let d := (1 + ε/3) / (ε/3)^2
  have ht0 : 0 ≤ θ := by unfold θ; positivity
  have ht1 : 0 ≤ 1 - θ := by unfold θ; nlinarith
  have hscale : θ * d = 3/4 * (1 + ε/3) := by
    unfold θ d
    field_simp
    ring
  have hs : θ * d + θ - 1 ≤ 0 := by
    rw [hscale]
    unfold θ
    nlinarith
  have hc : 3/2 - ε^2/8 ≤ 3/2 - ε^3/24 := by
    have := mul_nonneg (sq_nonneg ε) (show 0 ≤ 3 - ε by linarith)
    linarith
  calc
    min A B = (1-θ) * min A B + θ * min A B := by ring
    _ ≤ (1-θ) * (3/2 * (L + P) - Δ) + θ * ((3/2 - ε/2) * L + d * Δ) :=
      add_le_add (mul_le_mul_of_nonneg_left ((min_le_left A B).trans hA) ht1)
        (mul_le_mul_of_nonneg_left ((min_le_right A B).trans hB) ht0)
    _ = (3/2 - ε^3/24) * L + (3/2 - ε^2/8) * P + (θ*d + θ - 1) * Δ := by
      unfold θ
      ring
    _ ≤ (3/2 - ε^3/24) * L + (3/2 - ε^3/24) * P + 0 :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hP))
        (mul_nonpos_of_nonpos_of_nonneg hs hΔ)
    _ = (3/2 - ε^3/24) * (L + P) := by ring

/-- The strict ratio from the two uncombined cost bounds. -/
theorem strict {V : Type} [Fintype V] [DecidableEq V] {ε L A B : ℚ}
    (K : Finset V) (y π : V → ℚ) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hL : 0 ≤ L) (hy : ∀ v, y v ≤ 1) (hp : ∀ v, 0 ≤ π v)
    (hA : A ≤ 3/2 * L + ∑ v, charge K y π v)
    (hB : B ≤ (3/2 - ε) * (L / (1 - ε/3)) + missedBound (ε/3) y π) :
    min A B ≤ (3/2 - ε^3/24) * (L + penalty y π) := by
  rw [first_estimate L K y π hy] at hA
  exact cheaper_bound he he' (penalty_nonneg hy hp) (saving_nonneg hy hp)
    hA (hB.trans (second_estimate y π he he' hL hy hp))

def kko : ℚ := 1 / 10^36

theorem kko_pos : 0 < kko := by unfold kko; positivity

theorem kko_range : kko ≤ 1/2 := by unfold kko; norm_num

theorem kko_cube : kko^3 = 1 / 10^108 := by
  unfold kko
  rw [div_pow, one_pow, ← pow_mul]

theorem kko_strict : (3/2 : ℚ) - (1 / 10^108)/24 < 3/2 := by
  exact sub_lt_self _ (by positivity)

/-- Exact substitution in the transfer, independently of the source of the
ordinary-TSP cost bound. -/
theorem strict_kko {V : Type} [Fintype V] [DecidableEq V] {L A B : ℚ}
    (K : Finset V) (y π : V → ℚ)
    (hL : 0 ≤ L) (hy : ∀ v, y v ≤ 1) (hp : ∀ v, 0 ≤ π v)
    (hA : A ≤ 3/2 * L + ∑ v, charge K y π v)
    (hB : B ≤ (3/2 - kko) * (L / (1 - kko/3)) + missedBound (kko/3) y π) :
    min A B ≤ (3/2 - (1 / 10^108)/24) * (L + penalty y π) := by
  rw [← kko_cube]
  exact strict K y π kko_pos kko_range hL hy hp hA hB


section Threshold
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Terminal set chosen by the second algorithm. -/
def high (η : ℚ) (y : V → ℚ) : Finset V := Finset.univ.filter fun v => 1 - η ≤ y v

omit [DecidableEq V] in
theorem mem_high {η : ℚ} {y : V → ℚ} {v : V} :
    v ∈ high η y ↔ 1 - η ≤ y v := by
  simp [high]

omit [DecidableEq V] in
theorem root_high {η : ℚ} {y : V → ℚ} {r : V} (hη : 0 ≤ η) (hr : y r = 1) :
    r ∈ high η y := by
  rw [mem_high, hr]
  exact sub_le_self _ hη

def scale (η : ℚ) (x : E → ℚ) (e : E) : ℚ := x e / (1 - η)

omit [Fintype E] in
theorem scale_nonneg {η : ℚ} {x : E → ℚ} (hη : 0 < 1 - η) (hx : ∀ e, 0 ≤ x e)
    (e : E) : 0 ≤ scale η x e := div_nonneg (hx e) hη.le

omit [Fintype E] in
theorem mass_scale (η : ℚ) (x : E → ℚ) (F : Finset E) :
    mass (scale η x) F = mass x F / (1 - η) := by
  unfold mass scale
  rw [Finset.sum_div]

theorem cost_scale (η : ℚ) (c x : E → ℚ) :
    cost c (scale η x) = cost c x / (1 - η) := by
  unfold cost scale
  simp_rw [← mul_div_assoc]
  rw [Finset.sum_div]

theorem cut_compl (g : Graph V E) (S : Finset V) : g.cut Sᶜ = g.cut S := by
  ext e
  simp [Graph.cut, and_comm, or_comm]

/-- The cut requirements for routing through a specified set of terminals,
with arbitrary Steiner vertices. -/
def TerminalCuts (g : Graph V E) (H : Finset V) (z : E → ℚ) : Prop :=
  ∀ (S : Finset V) (v w : V), v ∈ H → w ∈ H → v ∈ S → w ∉ S → 2 ≤ mass z (g.cut S)

/-- Even when the input LP has only rooted inequalities, the scaled vector
covers both orientations of every cut separating two high vertices. -/
theorem high_cuts {g : Graph V E} {r : V} {x : E → ℚ} {y : V → ℚ} {η : ℚ}
    (hη : 0 < 1 - η)
    (hcut : ∀ (S : Finset V), r ∉ S → ∀ v ∈ S, 2 * y v ≤ mass x (g.cut S)) :
    TerminalCuts g (high η y) (scale η x) := by
  have step (S : Finset V) (hr : r ∉ S) (v : V) (hv : v ∈ high η y) (hs : v ∈ S) :
      2 ≤ mass (scale η x) (g.cut S) := by
    rw [mass_scale, le_div_iff₀ hη]
    exact (mul_le_mul_of_nonneg_left (mem_high.mp hv) (by norm_num : (0 : ℚ) ≤ 2)).trans
      (hcut S hr v hs)
  intro S v w hv hw hvS hwS
  by_cases hr : r ∈ S
  · rw [← cut_compl g S]
    exact step Sᶜ (by simpa using hr) w hw (Finset.mem_compl.mpr hwS)
  · exact step S hr v hv hvS

end Threshold

section Witness
variable {V W : Type} [Fintype V] [DecidableEq V]

/-- Travel and penalties of a candidate walk. -/
def objective (travel : W → ℚ) (visit : W → Finset V) (π : V → ℚ) (w : W) : ℚ :=
  travel w + ∑ v, if v ∈ visit w then 0 else π v

theorem covering_bound (travel : W → ℚ) (visit : W → Finset V) {w : W}
    {π y : V → ℚ} {η : ℚ} (hp : ∀ v, 0 ≤ π v) (hv : high η y ⊆ visit w) :
    objective travel visit π w ≤ travel w + missedBound η y π := by
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro v _
  by_cases h : 1 - η ≤ y v
  · rw [ite_eq_left (hv (mem_high.mpr h)), ite_eq_left h]
  · rw [ite_eq_right h]
    split
    · exact hp v
    · exact le_rfl

/-- A deterministic choice, retaining the first witness on ties. -/
def cheaper (f : W → ℚ) (a b : W) : W := if f a ≤ f b then a else b

theorem cheaper_cost (f : W → ℚ) (a b : W) :
    f (cheaper f a b) = min (f a) (f b) := by
  unfold cheaper
  split
  · rename_i h; exact (min_eq_left h).symm
  · rename_i h; exact (min_eq_right (not_le.mp h).le).symm

theorem cheaper_valid (f : W → ℚ) {good : W → Prop} {a b : W} (ha : good a) (hb : good b) :
    good (cheaper f a b) := by
  unfold cheaper
  split <;> assumption

variable {E : Type} [Fintype E]

/-- Transfer in the original graph. The second input is a terminal routing
routine relative to the cut relaxation, including one- and two-terminal
instances. This formulation makes the interface to the metric reduction
explicit. No optimality assumption on the fractional point is needed. -/
theorem reduction (g : Graph V E) (r : V) (c x : E → ℚ) (π y : V → ℚ)
    (travel : W → ℚ) (visit : W → Finset V) (good : W → Prop)
    {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (hc : ∀ e, 0 ≤ c e) (hx : ∀ e, 0 ≤ x e)
    (hp : ∀ v, 0 ≤ π v) (hy : ∀ v, y v ≤ 1) (hr : y r = 1)
    (hcut : ∀ (S : Finset V), r ∉ S → ∀ v ∈ S, 2 * y v ≤ mass x (g.cut S))
    (K : Finset V) (a : W) (ha : good a)
    (hA : objective travel visit π a ≤ 3/2 * cost c x + ∑ v, charge K y π v)
    (route : ∀ (H : Finset V) (z : E → ℚ), r ∈ H → (∀ e, 0 ≤ z e) →
      TerminalCuts g H z → ∃ b, good b ∧ H ⊆ visit b ∧ travel b ≤ (3/2 - ε) * cost c z) :
    ∃ b, good b ∧ high (ε/3) y ⊆ visit b ∧
      good (cheaper (objective travel visit π) a b) ∧
      objective travel visit π (cheaper (objective travel visit π) a b) ≤
        (3/2 - ε^3/24) * (cost c x + penalty y π) := by
  have hη := scale_pos he'
  have hL : 0 ≤ cost c x := Finset.sum_nonneg fun e _ => mul_nonneg (hc e) (hx e)
  obtain ⟨b, hb, hv, hl⟩ := route (high (ε/3) y) (scale (ε/3) x)
    (root_high (by positivity) hr) (scale_nonneg hη hx) (high_cuts hη hcut)
  refine ⟨b, hb, hv, cheaper_valid _ ha hb, ?_⟩
  rw [cheaper_cost (objective travel visit π)]
  rw [cost_scale] at hl
  exact strict K y π he he' hL hy hp hA
    ((covering_bound travel visit hp hv).trans (add_le_add hl le_rfl))

end Witness

end PCTSP.Transfer
