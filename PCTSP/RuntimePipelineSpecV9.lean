module

public import PCTSP.RuntimePipelineTimeV9
public import PCTSP.RuntimeDirectionLoopV9
public import PCTSP.RuntimeFinalSpecV9

@[expose] public section

namespace PCTSP.RuntimePipeline
open Finset Model Model.PointwiseV7 WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ} (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable {r : V} {c x u : E → ℚ} {π β y : V → ℚ}
variable {K T : Finset V} {B : Finset E}

def prepared (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun a => π a / 4))
    (regions frozen parts : List (Finset V)) (log : List RuntimeScan.Merge)
    (x u : E → ℚ) : RuntimePreprocess.Output :=
  let l := fun e => c e - Second.load g d.second.active d.second.dur e
  let z := fun e => x e / 2 + u e
  (true,((RuntimeDirection.pack g v k T d.f.D regions l d.second.dur,values k z),
    (((netPack g v k,(v r).val),(log,(frozen.map (mask v),parts.map (mask v)))),
      (mask v K,mask k B))))

theorem finish_prepared (kernel : RuntimeJoinInput.KBound)
    (tree : First.Trace g r c β K T B)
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
      ∑ a, if a ∈ K then 4 * (1-y a) * β a else -(2 * y a * β a)) :
    ∃ (a : Assembly g r c π β) (route : ExecutableEulerV8.Route V E),
      finish kernel (prepared g v k tree d regions frozen parts log x u) =
        (true,(mask v a.W,(RuntimeEuler.packN k a.output,RuntimeEuler.packRoute v k route))) ∧
      ExecutableEulerV8.Valid g r route ∧ ExecutableEulerV8.finish r route = r ∧
      ExecutableEulerV8.visits r route = a.W ∧ ExecutableEulerV8.counts route = a.output ∧
      route.length ≤ 4*ne ∧
      value c π a.W a.output ≤ 3/2 * cost c x + ∑ j,
        if j ∈ a.K then 4 * (1-y j) * β j
        else (1-y j / 4) * π j - 2 * y j * β j := by
  let grow := d.second
  let U := grow.active
  let l := fun e => c e - Second.load g U grow.dur e
  let z := fun e => x e / 2 + u e
  have hz : EJ.Feas g T z := supplement_feasible tree p u hu ho
  have hU : U ⊆ d.f.fam := filter_subset _ _
  have hpos : ∀ S ∈ U, 0 < grow.dur S := fun _ h => (mem_filter.mp h).2
  have hq : ∀ S ∈ U, Disjoint S K := fun S h => grow.outside S (hU h) (hpos S h)
  have ht : ∀ S ∈ U, Disjoint T S := fun S h => ((hq S h).mono_right tree.terminals).symm
  have hw : ∀ S ∈ U, 0 ≤ grow.dur S := fun S h => (hpos S h).le
  have hl : ∀ e, 0 ≤ l e := by
    intro e
    unfold l U
    rw [grow.load_active]
    exact sub_nonneg.mpr (grow.feasible e)
  have hl0 : ∀ e ∈ d.f.D, l e = 0 := by
    intro e he
    unfold l U
    rw [grow.load_active,grow.tight e he,sub_self]
  have hEven : Even T.card := Join.even (show Join g T B from tree.parity)
  let vs := (List.finRange nv).map v.symm
  let es := (List.finRange ne).map k.symm
  have hv : ∀ a : V, a ∈ vs := fun a => List.mem_map.mpr ⟨v a,List.mem_finRange _,v.symm_apply_apply _⟩
  have he : ∀ a : E, a ∈ es := fun a => List.mem_map.mpr ⟨k a,List.mem_finRange _,k.symm_apply_apply _⟩
  obtain ⟨n,J,hr,_,hj,hm,hcost,_⟩ := RuntimeDirection.roundState_spec g v k T regions l grow.dur
    d.f hEven (by rw [hregions]; exact hU) (by rw [hregions]; exact hq) (by rw [hregions]; exact ht)
    hl0 hl (by rw [hregions]; exact hw) vs es hv he hreg kernel z hz
  obtain ⟨a,route,haK,haT,haB,haJ,haU,haDur,hraw,hvalid,hclosed,hvis,hcounts,hlen⟩ :=
    RuntimeFinal.finish_correct g v k log frozen parts tree d hfrozen hparts (hscan J) hj hm
  have hfirst : (∑ e ∈ a.B,c e) + cost c u ≤ cost c x +
      ∑ j, if j ∈ a.K then 4*(1-y j)*β j else -(2*y j*β j) := by
    simpa only [haB,haK] using h₁
  have henergy : score g (fun e => c e - Second.load g a.grow.active a.grow.dur e)
      a.grow.active a.grow.dur a.J ≤ Interpolation.energy g
      (fun e => c e - Second.load g a.grow.active a.grow.dur e)
      a.grow.active a.grow.dur (fun e => x e/2+u e) := by
    rw [haU,haDur,haJ]
    rw [hregions] at hcost
    exact hcost
  refine ⟨a,route,?_,hvalid,hclosed,hvis,hcounts,hlen,a.bound p u hu hfirst henergy⟩
  unfold finish
  change (true && (round kernel (RuntimeDirection.pack g v k T d.f.D regions l grow.dur,values k z)).2.1,
    RuntimeFinal.finish (finalInput _ (round kernel (RuntimeDirection.pack g v k T d.f.D regions l grow.dur,values k z)).2.2)) = _
  rw [show round kernel (RuntimeDirection.pack g v k T d.f.D regions l grow.dur,values k z) =
    ([],(true,mask k J)) from hr]
  exact congrArg (fun q => (true,q)) hraw

#print axioms finish_prepared
end PCTSP.RuntimePipeline
