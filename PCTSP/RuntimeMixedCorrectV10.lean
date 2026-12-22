module

public import PCTSP.RuntimeMixedDecodeSpecV10
public import PCTSP.RuntimeStrictCompleteV9

@[expose] public section

/-! The exact same native machine for the chain compiler and decoder satisfies
its mixed-prize LP-relative specification and polynomial bit-time bound. -/
namespace PCTSP.RuntimeMixed
open Finset Model Edges Turing.MultiTapeTM WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

section Cast
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
  {G : Graph A B} {r : A} {x : B → ℚ} {y : A → ℚ}

theorem cast_feasible (hf : Feasible G r x y) :
    RealFeasible G r (fun e => (x e : ℝ)) (fun v => (y v : ℝ)) := by
  refine ⟨fun e => ?_,fun v => ?_,fun v => ?_,?_,?_⟩
  · exact_mod_cast hf.hx e
  · exact_mod_cast hf.hy0 v
  · exact_mod_cast hf.hy1 v
  · exact_mod_cast hf.hyr
  · intro S hs v hv
    have H := hf.hcut S hs v hv
    unfold mass at H
    exact_mod_cast H

theorem realLP_cast (c : B → ℚ) (π : A → ℚ) :
    realLP c π (fun v => (y v : ℝ)) (fun e => (x e : ℝ)) = (lp c π y x : ℝ) := by
  simp [realLP,lp,cost]

end Cast

/-- The native mixed-prize output realizes an exact rooted walk, with bounds
against both the real mixed cut LP and all integral rooted walks. -/
def Correct (p : Input) (h : InputValid p) (o : Output) (α : ℚ) : Prop :=
  let g := RuntimeInputV9.typedGraph p.1 h.base
  let r := RuntimeInputV9.typedRoot p.1 h.base
  let c := RuntimeInputV9.typedCost p.1
  let π := RuntimeInputV9.typedPrize p.1
  let a := edgePrize p
  ∃ (W : Finset (V p)) (w : E p → ℕ) (route : ExecutableEulerV8.Route (V p) (E p)),
    RuntimeStrictBudget.RouteOutput p.1 h.base o W w route ∧ Walk g r r W w ∧
    (∀ x y q, RealMixedLP g r x y q →
      (mixedIntegral c a π W w : ℝ) ≤ (α : ℝ) * realMixedValue c a π x y q) ∧
    (∀ W' w', Walk g r r W' w' → mixedIntegral c a π W w ≤ α * mixedIntegral c a π W' w')

variable (p : Input) (h : InputValid p)
local notation "g" => RuntimeInputV9.typedGraph p.1 h.base
local notation "r" => RuntimeInputV9.typedRoot p.1 h.base
local notation "c" => RuntimeInputV9.typedCost p.1
local notation "π" => RuntimeInputV9.typedPrize p.1
local notation "a" => edgePrize p
local notation "vr" => Equiv.refl (V p)
local notation "er" => Equiv.refl (E p)

/-- Transfer a rational mixed-prize bound for this very walk, not merely
existence of some rounding, to every real feasible point. -/
theorem real_bound {W : Finset (V p)} {w : E p → ℕ} (ht : Tour g r W w)
    {α : ℚ} (ha : 0 ≤ α)
    (hu : ∀ x y q, MixedLP g r x y q → mixedIntegral c a π W w ≤ α * mixedValue c a π x y q) :
    ∀ x y q, RealMixedLP g r x y q →
      (mixedIntegral c a π W w : ℝ) ≤ (α : ℝ) * realMixedValue c a π x y q := by
  intro x y q hf
  have hs := (hf.system _).conj (RealMixedLP.objective c a π x y q)
  obtain ⟨t,z,⟨hz,hzt⟩,htu⟩ := hs.rationalize
    ⟨mixedValue c a π (counts w) (ind W) (hits w),
      RealMixedLP.pack (counts w) (ind W) (hits w),integral_feasible ht,le_rfl⟩
    (fun _ ⟨_,hfe,hb⟩ => (mixed_nonneg (RuntimeInputV9.typedCost_nonneg p.1 h.base)
        (edgePrize_nonneg p h) (RuntimeInputV9.typedPrize_nonneg p.1 h.base) hfe).trans hb)
  have hbound := (hu _ _ _ hz).trans (mul_le_mul_of_nonneg_left hzt ha)
  exact (by exact_mod_cast hbound :
    (mixedIntegral c a π W w : ℝ) ≤ (α : ℝ) * t).trans
      (mul_le_mul_of_nonneg_left htu (by exact_mod_cast ha))

/-- The raw chain decoder and the exact subdivision lift interact with the
vertex algorithm on its actual output, and preserve the factor loss 1+1/k. -/
theorem decode_correct (k : ℕ) (hk : 0 < k) {α : ℚ} (ha : 0 ≤ α)
    {o : Output} (ho : RuntimePipeline.Correct (split k p) (split_valid k p h) o α) :
    Correct p h (decodeResult k p o) (α * ((k:ℚ)+1)/k) := by
  obtain ⟨W,z,route,hr,hw,hb,_⟩ := ho
  obtain ⟨j,hj⟩ := least_links (z ∘ eLabel k p)
  have heq := hr.1
  rw [heq] at hr
  obtain ⟨W₀,route₀,hs,ht₀,hout⟩ := decodeResult_spec k p h W z route hr j hj
  let w := decode (W.map (vLabel k p).symm.toEmbedding) (z ∘ eLabel k p) j c a
  have hs' := decode_cost hk (split_tour k p h hw.tour) hj hs
    (RuntimeInputV9.typedCost_nonneg p.1 h.base) (edgePrize_nonneg p h)
    (RuntimeInputV9.typedPrize_nonneg p.1 h.base)
  rw [split_value k p W z] at hs'
  have hu : ∀ x y q, MixedLP g r x y q →
      mixedIntegral c a π W₀ w ≤ α * ((k:ℚ)+1)/k * mixedValue c a π x y q := by
    intro x y q hf
    have hv := hb _ _ (cast_feasible (split_lift k p h hf))
    rw [realLP_cast, split_lp k p hk x y q] at hv
    have hv' : value (RuntimeInputV9.typedCost (split k p)) (RuntimeInputV9.typedPrize (split k p)) W z
        ≤ α * mixedValue c a π x y q := by exact_mod_cast hv
    have H := hs'.trans (mul_le_mul_of_nonneg_left hv' (by positivity))
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by exact_mod_cast hk : 0 < (k : ℚ))).mpr
    linarith only [H]
  have hreal := real_bound p h ht₀ (by positivity) hu
  refine ⟨W₀,w,route₀,?_,ht₀.euler,hreal,?_⟩
  · rw [heq]
    exact hout
  · intro W' w' hw'
    simpa [integral_value] using hu (counts w') (ind W') (hits w') (integral_feasible hw'.tour)

/-- Any native vertex algorithm with factor α transfers to the native
mixed-prize instance (including a certified correct route). -/
theorem runWith_correct (k : ℕ) (hk : 0 < k) {α : ℚ} (ha : 0 ≤ α)
    {A : RuntimeInputV9.Input → Output}
    (hA : ∀ p' (h' : RuntimeInputV9.Valid p'), Connected (RuntimeInputV9.typedGraph p' h') →
      RuntimePipeline.Correct p' h' (A p') α) (conn : Connected g) :
    Correct p h (runWith k A p) (α * ((k:ℚ)+1)/k) :=
  decode_correct p h k hk ha (hA _ _ (split_connected k p h conn))

/-- Unconditional native mixed-prize theorem at any fixed positive chain
length; in particular this certifies a polynomial scheme for any fixed
factor strictly above 3/2. -/
theorem uniform_mixed (k : ℕ) (hk : 0 < k) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime (runWith k (RuntimePipeline.run K)) inputEnc outputEnc ∧
      ∀ p (h : InputValid p), Connected (RuntimeInputV9.typedGraph p.1 h.base) →
        Correct p h (runWith k (RuntimePipeline.run K) p) ((3/2) * ((k:ℚ)+1)/k) := by
  obtain ⟨K,hK,hA⟩ := RuntimePipeline.uniform_three_halves
  exact ⟨K,runWith_time k hK,fun p h => runWith_correct p h k hk (by norm_num) hA⟩

/-- The precise chain length in the current manuscript suffices for its
claimed mixed-prize constant. -/
theorem strict_factor {ε : ℚ} (hε : 0 < ε) {k : ℕ} (hk : 72/ε^3 ≤ (k:ℚ)) :
    (3/2-ε^3/16)*((k:ℚ)+1)/k ≤ 3/2-ε^3/24 := by
  have h3 := pow_pos hε 3
  have hk0 : 0 < (k:ℚ) := (div_pos (by norm_num) h3).trans_le hk
  apply (div_le_iff₀ hk0).mpr
  have hk' := (div_le_iff₀ h3).mp hk
  nlinarith only [hk',h3]

/-- The factor can be increased without changing the actual output. -/
theorem Correct.mono {o : Output} {α β : ℚ} (hαβ : α ≤ β)
    (ho : Correct p h o α) : Correct p h o β := by
  obtain ⟨W,w,route,hr,hw,hreal,hint⟩ := ho
  have hc := RuntimeInputV9.typedCost_nonneg p.1 h.base
  have ha := edgePrize_nonneg p h
  have hπ := RuntimeInputV9.typedPrize_nonneg p.1 h.base
  refine ⟨W,w,route,hr,hw,?_ ,?_⟩
  · intro x y q hf
    apply (hreal x y q hf).trans
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast hαβ)
    unfold realMixedValue
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact sum_nonneg (fun e _ => mul_nonneg (by exact_mod_cast hc e) (hf.hx e))
    · exact sum_nonneg (fun e _ => mul_nonneg
        (sub_nonneg.mpr ((hf.qa e).trans (hf.hy1 ((g).a e)))) (by exact_mod_cast ha e))
    · exact sum_nonneg (fun v _ => mul_nonneg (sub_nonneg.mpr (hf.hy1 v)) (by exact_mod_cast hπ v))
  · intro W' w' hw'
    apply (hint W' w' hw').trans
    apply mul_le_mul_of_nonneg_right hαβ
    rw [← integral_value]
    exact mixed_nonneg hc ha hπ (integral_feasible hw'.tour)

/-- Unconditional native approximation within every fixed additive
positive rational tolerance of three halves (as in the appendix). -/
theorem uniform_plus {κ : ℚ} (hκ : 0 < κ) :
    ∃ (k : ℕ) (K : RuntimeJoinInput.KBound),
      ComputableInPolyTime (runWith k (RuntimePipeline.run K)) inputEnc outputEnc ∧
      ∀ p (h : InputValid p), Connected (RuntimeInputV9.typedGraph p.1 h.base) →
        Correct p h (runWith k (RuntimePipeline.run K) p) (3/2+κ) := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((3/2:ℚ)/κ)
  have hk0' : 0 < (k:ℚ) := (div_pos (by norm_num) hκ).trans_le hk
  have hk0 : 0 < k := by exact_mod_cast hk0'
  have hfac : (3/2 : ℚ)*((k:ℚ)+1)/k ≤ 3/2+κ := by
    apply (div_le_iff₀ hk0').mpr
    have H := (div_le_iff₀ hκ).mp hk
    linarith only [H]
  obtain ⟨K,hK,hA⟩ := uniform_mixed k hk0
  exact ⟨k,K,hK,fun p h conn => Correct.mono p h hfac (hA p h conn)⟩

/-- The native strict-factor mixed-prize pipeline. Only the external metric
subroutine's proof obligations remain, exactly as for the vertex pipeline.
The reduction itself, all route decoding, the comparison to every real LP
point, and bit time are unconditional. -/
theorem uniform_strict_mixed {η : ℚ} (hη : 0 < η) (hη' : η < 1)
    (k : ℕ) (hk : 72/(2*η)^3 ≤ (k:ℚ))
    {metric : RuntimeStrictBudget.MetricInput → RuntimeStrictBudget.Output}
    (hm : RuntimeStrictBudget.MetricCorrect (2*η) metric)
    (ht : ComputableInPolyTime metric RuntimeStrictBudget.metricEnc RuntimeStrictBudget.outputEnc) :
    ∃ K : RuntimeJoinInput.KBound,
      ComputableInPolyTime (runWith k (RuntimeStrictBudget.runWithMetric K η metric)) inputEnc outputEnc ∧
      ∀ p (h : InputValid p), Connected (RuntimeInputV9.typedGraph p.1 h.base) →
        Correct p h (runWith k (RuntimeStrictBudget.runWithMetric K η metric) p) (3/2-(2*η)^3/24) := by
  have hε : 0 < 2*η := by positivity
  have hk0' : 0 < (k:ℚ) := (div_pos (by norm_num) (pow_pos hε 3)).trans_le hk
  have hk0 : 0 < k := by exact_mod_cast hk0'
  have hα : 0 ≤ (3/2-(2*η)^3/16) := by
    have hu := pow_le_pow_left₀ (show (0:ℚ) ≤ 2*η by positivity)
      (show 2*η ≤ 2 by linarith) 3
    linarith
  obtain ⟨K,hK,hA⟩ := RuntimeStrictBudget.uniform_strict hη hη' hm ht
  refine ⟨K,runWith_time k hK,fun p h conn => ?_⟩
  exact Correct.mono p h (strict_factor hε hk) (runWith_correct p h k hk0 hα hA conn)

/-- Fixed, input-independent chain length at the KKO approximation
constant. Although huge, it gives polynomial time in the bit model
for this fixed approximation ratio. -/
def kkoChain : ℕ := 72 * 10^108

/-- KKO-specialized transfer from whatever native vertex implementation
is certified at the manuscript's strict vertex factor. This is intentionally
generic in the actual algorithm, so the exact-epigraph implementation can
be substituted without any change to the mixed reduction. -/
theorem kko_mixed_transfer {A : RuntimeInputV9.Input → Output}
    (ht : ComputableInPolyTime A RuntimeInputV9.inputEnc outputEnc)
    (hA : ∀ p' (h' : RuntimeInputV9.Valid p'), Connected (RuntimeInputV9.typedGraph p' h') →
      RuntimePipeline.Correct p' h' (A p') (3/2-(1/10^108)/16)) :
    ComputableInPolyTime (runWith kkoChain A) inputEnc outputEnc ∧
    ∀ p (h : InputValid p), Connected (RuntimeInputV9.typedGraph p.1 h.base) →
      Correct p h (runWith kkoChain A p) (3/2-(1/10^108)/24) := by
  refine ⟨runWith_time kkoChain ht,fun p h conn => ?_⟩
  have hk : 0 < kkoChain := by unfold kkoChain; positivity
  have ha : (0:ℚ) ≤ 3/2-(1/10^108)/16 := by norm_num
  have hfac := strict_factor Transfer.kko_pos (k := kkoChain) (by
    rw [Transfer.kko_cube]
    norm_num [kkoChain])
  rw [Transfer.kko_cube] at hfac
  exact Correct.mono p h hfac (runWith_correct p h kkoChain hk ha hA conn)

#print axioms decode_correct
#print axioms PCTSP.RuntimeMixed.uniform_mixed
#print axioms strict_factor
#print axioms uniform_plus
#print axioms uniform_strict_mixed
#print axioms kko_mixed_transfer
end PCTSP.RuntimeMixed
