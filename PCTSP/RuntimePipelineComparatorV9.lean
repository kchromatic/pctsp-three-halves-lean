module

public import PCTSP.RuntimePipelineSpecV9
public import PCTSP.NativeAssemblyV8

@[expose] public section

namespace PCTSP.RuntimePipeline
open Finset Model Model.PointwiseV7 WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ} (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable {r : V} {c x u : E → ℚ} {π y : V → ℚ}
variable {K T : Finset V} {B : Finset E}

/-- The prepared pipeline with the 3/8 first budget approximates the
selected optimum LP point, every real LP comparator, and every rooted
closed walk. Its actual output is the packed closed route. -/
theorem finish_prepared_comparator (kernel : RuntimeJoinInput.KBound)
    (tree : First.Trace g r c (fun a => 3 * π a / 8) K T B)
    (d : Growth.Finished g K false c (fun a => π a / 4))
    (regions frozen parts : List (Finset V)) (log : List RuntimeScan.Merge)
    (hregions : regions.toFinset = d.second.active) (hreg : regions.Nodup)
    (hfrozen : ∀ C, C ∈ frozen ↔ d.inactiveSet C)
    (hparts : parts.toFinset = d.f.P)
    (hscan : ∀ J : Finset E, ∃ (D : Finset E) (head : E → V),
      (RuntimeFinal.scan (RuntimeFinal.pack g v k r K B J log frozen parts)).2.1 = mask k D ∧
        D ⊆ d.f.D ∧ Scan.Result g d.f.fam (d.f.survivors (marks g K J)) (marks g K J) D head)
    (p : Feasible g r x y) (hu : ∀ e, 0 ≤ u e)
    (ho : ∀ S : Finset V, r ∉ S → oddCut T S →
      1 ≤ mass (fun e => x e / 2 + u e) (g.cut S))
    (h₁ : (∑ e ∈ B, c e) + cost c u ≤ cost c x +
      ∑ a, if a ∈ K then 4 * (1-y a) * (3 * π a / 8) else -(2 * y a * (3 * π a / 8)))
    (hp : ∀ a, 0 ≤ π a)
    (hopt : ∀ x' y', RealFeasible g r x' y' → (lp c π y x : ℝ) ≤ realLP c π y' x') :
    ∃ (a : Assembly g r c π (fun a => 3 * π a / 8)) (route : ExecutableEulerV8.Route V E),
      finish kernel (prepared g v k tree d regions frozen parts log x u) =
        (true,(mask v a.W,(RuntimeEuler.packN k a.output,RuntimeEuler.packRoute v k route))) ∧
      ExecutableEulerV8.Valid g r route ∧ ExecutableEulerV8.finish r route = r ∧
      ExecutableEulerV8.visits r route = a.W ∧ ExecutableEulerV8.counts route = a.output ∧
      route.length ≤ 4*ne ∧ Walk g r r a.W a.output ∧
      value c π a.W a.output ≤ 3/2 * lp c π y x ∧
      (∀ x' y', RealFeasible g r x' y' →
        (value c π a.W a.output : ℝ) ≤ 3/2 * realLP c π y' x') ∧
      (∀ W n, Walk g r r W n →
        value c π a.W a.output ≤ 3/2 * value c π W n) := by
  obtain ⟨a,route,hraw,hvalid,hclosed,hvis,hcounts,hlen,hb⟩ :=
    finish_prepared g v k kernel tree d regions frozen parts log hregions hreg hfrozen hparts hscan p hu ho h₁
  have hLP : value c π a.W a.output ≤ 3/2 * lp c π y x := by
    refine hb.trans ?_
    rw [lp,mul_add,mul_sum]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro w _
    have h := mul_nonneg (sub_nonneg.mpr (p.hy1 w)) (hp w)
    split <;> linarith only [h]
  have hreal := against_real_from_optimal hopt hLP
  refine ⟨a,route,hraw,hvalid,hclosed,hvis,hcounts,hlen,a.walk,hLP,hreal,?_⟩
  intro W n hn
  have hb' := hreal _ _ (NativeAssemblyV8.walk_real_feasible g r W n hn)
  rw [NativeAssemblyV8.walk_real_value] at hb'
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using hb'

#print axioms finish_prepared_comparator
end PCTSP.RuntimePipeline
