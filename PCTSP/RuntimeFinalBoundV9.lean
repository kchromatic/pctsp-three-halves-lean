module

public import PCTSP.RuntimeFinalSpecV9

@[expose] public section

/-! Three-halves bound for the actual decoded raw final assembly, with
precisely the computed first tree, supplement, interpolation result,
and second-growth data. -/
namespace PCTSP.RuntimeFinal
open Finset Model PointwiseV7 Interpolation DiscountedV6 WTAP.Frontier.Flow RuntimeGraphOps
variable {X Y : Type} [LinearOrder X] [Fintype X] [DecidableEq Y] [Fintype Y]
variable {nv ne : ℕ}
variable (g : Graph X Y) (v : X ≃ Fin nv) (k : Y ≃ Fin ne)
variable {r : X} {K T : Finset X} {B J : Finset Y}
variable {c x : Y → ℚ} {π β y : X → ℚ}
variable (log : List RuntimeScan.Merge) (frozen parts : List (Finset X))
local notation "R" => Model.marks g K J
local notation "p" => pack g v k r K B J log frozen parts

theorem finish_bound
    (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun x => π x/4))
    (hfrozen : ∀ C, C ∈ frozen ↔ d.inactiveSet C)
    (hparts : parts.toFinset = d.f.P)
    (hscan : ∃ (D : Finset Y) (head : Y → X),
      (scan p).2.1 = mask k D ∧ D ⊆ d.f.D ∧
        Scan.Result g d.f.fam (d.f.survivors R) R D head)
    (hj : Join g T J) (hm : Minimal g T J)
    (feas : Feasible g r x y)
    (u : Y → ℚ) (hu : ∀ e, 0 ≤ u e)
    (h₁ : (∑ e ∈ B, c e) + cost c u ≤ cost c x +
      ∑ v, if v ∈ K then 4*(1-y v)*β v else -(2*y v*β v))
    (henergy : score g (fun e => c e - Second.load g d.second.active d.second.dur e)
      d.second.active d.second.dur J ≤
      energy g (fun e => c e - Second.load g d.second.active d.second.dur e)
        d.second.active d.second.dur (fun e => x e / 2 + u e)) :
    ∃ (a : Assembly g r c π β) (route : ExecutableEulerV8.Route X Y),
      a.K = K ∧ a.T = T ∧ a.B = B ∧ a.J = J ∧ a.grow.active = d.second.active ∧
      a.grow.dur = d.second.dur ∧
      finish p = (mask v a.W,(RuntimeEuler.packN k a.output,RuntimeEuler.packRoute v k route)) ∧
      ExecutableEulerV8.Valid g r route ∧ ExecutableEulerV8.finish r route = r ∧
      ExecutableEulerV8.visits r route = a.W ∧ ExecutableEulerV8.counts route = a.output ∧
      route.length ≤ 4*ne ∧ Walk g r r a.W a.output ∧
      value c π a.W a.output ≤ 3/2 * cost c x + ∑ v,
        if v ∈ a.K then 4*(1-y v)*β v else (1-y v/4)*π v - 2*y v*β v := by
  obtain ⟨a,route,haK,haT,haB,haJ,haactive,hadur,hfin,hvalid,hclosed,hvis,hcounts,hlen⟩ :=
    finish_correct g v k log frozen parts tree d hfrozen hparts hscan hj hm
  have hb := a.bound feas u hu
    (by simpa only [haB,haK] using h₁)
    (by simpa only [haactive,hadur,haJ] using henergy)
  exact ⟨a,route,haK,haT,haB,haJ,haactive,hadur,hfin,hvalid,hclosed,hvis,hcounts,hlen,a.walk,hb⟩

#print axioms finish_bound

theorem finish_three_halves
    (tree : First.Trace g r c (fun v => 3*π v/8) K T B)
    (d : Growth.Finished g K false c (fun x => π x/4))
    (hfrozen : ∀ C, C ∈ frozen ↔ d.inactiveSet C)
    (hparts : parts.toFinset = d.f.P)
    (hscan : ∃ (D : Finset Y) (head : Y → X),
      (scan p).2.1 = mask k D ∧ D ⊆ d.f.D ∧
        Scan.Result g d.f.fam (d.f.survivors R) R D head)
    (hj : Join g T J) (hm : Minimal g T J)
    (hp : ∀ v, 0 ≤ π v) (feas : Feasible g r x y)
    (u : Y → ℚ) (hu : ∀ e, 0 ≤ u e)
    (h₁ : (∑ e ∈ B, c e) + cost c u ≤ cost c x +
      ∑ v, if v ∈ K then 4*(1-y v)*(3*π v/8) else -(2*y v*(3*π v/8)))
    (henergy : score g (fun e => c e - Second.load g d.second.active d.second.dur e)
      d.second.active d.second.dur J ≤
      energy g (fun e => c e - Second.load g d.second.active d.second.dur e)
        d.second.active d.second.dur (fun e => x e / 2 + u e)) :
    ∃ (W : Finset X) (n : Y → ℕ) (route : ExecutableEulerV8.Route X Y),
      finish p = (mask v W,(RuntimeEuler.packN k n,RuntimeEuler.packRoute v k route)) ∧
      ExecutableEulerV8.Valid g r route ∧ ExecutableEulerV8.finish r route = r ∧
      ExecutableEulerV8.visits r route = W ∧ ExecutableEulerV8.counts route = n ∧
      route.length ≤ 4*ne ∧ Walk g r r W n ∧
      value c π W n ≤ 3/2 * lp c π y x := by
  obtain ⟨a,route,haK,haT,haB,haJ,haactive,hadur,hfin,hvalid,hclosed,hvis,hcounts,hlen⟩ :=
    finish_correct g v k log frozen parts tree d hfrozen hparts hscan hj hm
  obtain ⟨hw,hbound⟩ := a.three_halves hp feas u hu
    (by simpa only [haB,haK] using h₁)
    (by simpa only [haactive,hadur,haJ] using henergy)
  exact ⟨a.W,a.output,route,hfin,hvalid,hclosed,hvis,hcounts,hlen,hw,hbound⟩

#print axioms finish_three_halves
end PCTSP.RuntimeFinal
