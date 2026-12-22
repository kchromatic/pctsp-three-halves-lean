module

public import PCTSP.RuntimeFinalDecodedWorkV12
public import PCTSP.RuntimeFinalCountedV12
public import PCTSP.RuntimeNativeCountedV12

@[expose] public section

namespace PCTSP.RuntimeLPFree.Counted
open ExecutableGrowthV8.Counted
open Finset Model Model.PointwiseV7 WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps Turing.MultiTapeTM
set_option maxHeartbeats 1500000

def firstBudgetW (p : Input) : Work (List ℚ) :=
  mapRows (fun (x : ℚ) => ⟨3/8*x,1⟩) (RuntimeInputV9.prizes p)

theorem firstBudgetW_spec (p : Input) (hp : RuntimeInputV9.Valid p) :
    (firstBudgetW p).val = RuntimeInputV9.firstBudget p ∧
    (firstBudgetW p).steps ≤ 2*RuntimeInputV9.n p := by
  constructor
  · simp [firstBudgetW,mapRows_val,RuntimeInputV9.firstBudget,RuntimeInputV9.scaleList]
  · have hh := mapRows_bound (fun (x : ℚ) => ⟨3/8*x,1⟩) (RuntimeInputV9.prizes p) 1 (by simp)
    simpa [firstBudgetW,hp.prizes_len,Nat.mul_comm] using hh

/-- Conservative charge for graph/mask scans and the remaining fixed
row scans in preparation (including second-budget scaling). -/
def assemblyCap (n m : ℕ) := 100*(n+m+1)^3

def budgetedPrepW (p : Input) : Work Prepared :=
  let b := firstBudgetW p
  let a := RuntimePreprocess.Counted.prepareW (p,b.val)
  ⟨a.val,b.steps+a.steps+assemblyCap (RuntimeInputV9.n p) (RuntimeInputV9.m p)⟩

theorem budgetedPrepW_spec (p : Input) (hp : RuntimeInputV9.Valid p)
    (conn : Connected (RuntimeInputV9.typedGraph p hp)) :
    (budgetedPrepW p).val = prepare (p,RuntimeInputV9.firstBudget p) ∧
    (budgetedPrepW p).steps ≤
      RuntimePreprocess.Counted.prepareCap (RuntimeInputV9.n p) (RuntimeInputV9.m p)+
      2*RuntimeInputV9.n p+assemblyCap (RuntimeInputV9.n p) (RuntimeInputV9.m p) := by
  let β := fun a => 3*RuntimeInputV9.typedPrize p a/8
  have hb : ∀ a, 0 ≤ β a := fun a => by
    have := RuntimeInputV9.typedPrize_nonneg p hp a
    unfold β; positivity
  have h := RuntimePreprocess.Counted.prepareW_spec p hp β hb conn
  rw [← RuntimeInputV9.budget1_eq p hp] at h
  have hh := firstBudgetW_spec p hp
  simp only [budgetedPrepW,hh.1,h.1]
  constructor
  · trivial
  · have h1 := hh.2
    have h2 := h.2
    omega

def OptimizerWork (opt : Optimizer) (optW : RuntimeDirection.Params → Work RuntimeStrong.Result)
    (C e K f : ℕ) : Prop :=
  ∀ (V E : Type) [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    (nv ne : ℕ) (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
    {R : Finset V} (fr : Growth.Forest g R) (T : Finset V)
    (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ),
    regions.Nodup → regions.toFinset ⊆ fr.fam →
    let p := RuntimeDirection.pack g v k T fr.D regions l w
    (optW p).val = opt p ∧ (optW p).steps ≤ RuntimeStrong.runCap C e K f nv ne (2*nv)

/-- Both growths and preparation, counted optimizer, then
bounded replay of the actual final-stage executable. -/
def runW (optW : RuntimeDirection.Params → Work RuntimeStrong.Result)
    (finishW : RuntimeFinal.Input → ℕ → Work RuntimeFinal.Output) (p : Input) : Work Output :=
  let a := budgetedPrepW p
  let j := optW a.val.1
  let q := RuntimePipeline.finalInput a.val.2 j.val.2
  let z := finishW q (RuntimeFinal.finalCap (RuntimeInputV9.n p) (RuntimeInputV9.m p))
  ⟨(j.val.1,z.val),a.steps+j.steps+z.steps+4⟩

def fullCap (C e K f A b n m : ℕ) :=
  RuntimePreprocess.Counted.prepareCap n m+2*n+assemblyCap n m+
    RuntimeStrong.runCap C e K f n m (2*n)+
    A*(RuntimeFinal.finalCap n m+1)^b+A*(RuntimeFinal.finalCap n m+1)+4

theorem runW_spec {opt : Optimizer} {optW : RuntimeDirection.Params → Work RuntimeStrong.Result}
    {C e K f : ℕ} (hc : OptimizerCorrect opt) (hcount : OptimizerWork opt optW C e K f)
    {finishW : RuntimeFinal.Input → ℕ → Work RuntimeFinal.Output} {A b : ℕ}
    (hfinish : ∀ p l, (RuntimeFinal.inputEnc p).length ≤ l →
      (finishW p l).val = RuntimeFinal.finish p ∧
      (finishW p l).steps ≤ A*(l+1)^b+A*(l+1))
    (p : Input) (hp : RuntimeInputV9.Valid p)
    (conn : Connected (RuntimeInputV9.typedGraph p hp)) :
    (runW optW finishW p).val = RuntimeLPFree.run opt p ∧
    (runW optW finishW p).steps ≤ fullCap C e K f A b (RuntimeInputV9.n p) (RuntimeInputV9.m p) := by
  let n := RuntimeInputV9.n p
  let m := RuntimeInputV9.m p
  let V := Fin n
  let E := Fin m
  let g := RuntimeInputV9.typedGraph p hp
  let r := RuntimeInputV9.typedRoot p hp
  let c := RuntimeInputV9.typedCost p
  let π := RuntimeInputV9.typedPrize p
  let β := fun a : V => 3*π a/8
  let v := Equiv.refl V
  let k := Equiv.refl E
  obtain ⟨x,y,hxy,_⟩ := lp_real_min g r (RuntimeInputV9.typedCost_nonneg p hp)
    (RuntimeInputV9.typedPrize_nonneg p hp)
  have hβ : ∀ a, 0 ≤ β a := fun a => by
    have := RuntimeInputV9.typedPrize_nonneg p hp a
    unfold β π; positivity
  obtain ⟨S,T,B,tree,q,d,u,hd,hpre,hregions,hreg,hfrozen,hparts,hu,ho,_⟩ :=
    RuntimePreprocess.prepare_correct_typed_aux p hp conn hxy hβ
  let regions := RuntimePreprocess.activeList q.u.run q.rs
  let frozen := RuntimePreprocess.frozenList q.u.run q.rs
  let parts := RuntimePreprocess.partsList q.u.run q.rs
  let log := q.ls.map (RuntimeScan.packMerge v k)
  let grow := d.second
  let U := grow.active
  let l := fun e => c e - Second.load g U grow.dur e
  let z := fun e => x e/2+u e
  have hz : EJ.Feas g T z := supplement_feasible tree hxy u hu ho
  have hU : U ⊆ d.f.fam := filter_subset _ _
  have hpos : ∀ A ∈ U, 0 < grow.dur A := fun _ h => (mem_filter.mp h).2
  have hq : ∀ A ∈ U, Disjoint A S := fun A h => grow.outside A (hU h) (hpos A h)
  have ht : ∀ A ∈ U, Disjoint T A := fun A h => ((hq A h).mono_right tree.terminals).symm
  have hw : ∀ A ∈ U, 0 ≤ grow.dur A := fun A h => (hpos A h).le
  have hl : ∀ e, 0 ≤ l e := by
    intro e
    unfold l U c
    rw [grow.load_active]
    exact sub_nonneg.mpr (grow.feasible e)
  have hl0 : ∀ e ∈ d.f.D, l e = 0 := by
    intro e he
    unfold l U c
    rw [grow.load_active,grow.tight e he,sub_self]
  have hEven : Even T.card := Join.even (show Join g T B from tree.parity)
  obtain ⟨J,hraw,_,_,_⟩ := hc g v k T regions l grow.dur d.f hEven
    (by rw [hregions]; exact hU) (by rw [hregions]; exact hq) (by rw [hregions]; exact ht)
    hl0 hl (by rw [hregions]; exact hw) hreg ⟨z,hz⟩
  have hpack : prepare (p,List.ofFn β) =
      (RuntimeDirection.pack g v k T d.f.D regions l grow.dur,
        (((netPack g v k,(v r).val),(log,(frozen.map (mask v),parts.map (mask v)))),
          (mask v S,mask k B))) := by
    rw [prepare_eq _ (true,(List.ofFn x,List.ofFn y))]
    rw [hpre]
    rfl
  have hcount' := hcount V E n m g v k d.f T regions l grow.dur hreg
    (by rw [hregions]; exact hU)
  have hprep := budgetedPrepW_spec p hp conn
  rw [RuntimeInputV9.budget1_eq p hp,hpack] at hprep
  have hlog : log.length ≤ 2*n+1 := by
    have h1 := q.log_count
    have h2 := q.trail.count
    rw [(Fintype.card_congr v).trans (Fintype.card_fin n)] at h2
    simp [log]
    omega
  have hrs := RuntimeStrong.region_bound g q.rs q.u.run.f v q.nodup (by rw [q.fam])
  have hf : frozen.length ≤ 2*n+1 :=
    (List.length_filter_le _ _).trans (hrs.trans (by omega))
  have hpt : parts.length ≤ 2*n+1 :=
    (List.length_filter_le _ _).trans (hrs.trans (by omega))
  have hshape : ∀ a ∈ log, a.1.1.length = n ∧ a.1.2.length = n ∧ a.2 < m := by
    intro a ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact ⟨by simp [RuntimeScan.packMerge],by simp [RuntimeScan.packMerge],(k s.2).isLt⟩
  have hfsize := RuntimeFinal.pack_tape_bound g v k r S B J log frozen parts hlog hf hpt hshape
  have hF := hfinish (RuntimeFinal.pack g v k r S B J log frozen parts) (RuntimeFinal.finalCap n m) hfsize
  constructor
  · unfold runW RuntimeLPFree.run RuntimeLPFree.runBudgeted RuntimeLPFree.finish
    dsimp only
    rw [hprep.1,RuntimeInputV9.budget1_eq p hp,hpack,hcount'.1,hraw]
    exact congrArg (fun q => (true,q)) hF.1
  · unfold runW fullCap
    dsimp only
    have h1 := hprep.2
    change (budgetedPrepW p).steps ≤ RuntimePreprocess.Counted.prepareCap n m+2*n+assemblyCap n m at h1
    have h2 := hcount'.2
    have h3 := hF.2
    rw [hprep.1,hcount'.1,hraw]
    change (budgetedPrepW p).steps+
      (optW (RuntimeDirection.pack g v k T d.f.D regions l grow.dur)).steps+
      (finishW (RuntimeFinal.pack g v k r S B J log frozen parts) (RuntimeFinal.finalCap n m)).steps+4 ≤ _
    change _ ≤ RuntimePreprocess.Counted.prepareCap n m+2*n+assemblyCap n m+
      RuntimeStrong.runCap C e K f n m (2*n)+A*(RuntimeFinal.finalCap n m+1)^b+
      A*(RuntimeFinal.finalCap n m+1)+4
    omega

theorem native_full_counted :
    ∃ (opt : Optimizer) (f : Input → Work Output) (C e K d A b : ℕ),
      OptimizerCorrect opt ∧
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        (f p).val = RuntimeLPFree.run opt p ∧
        (f p).steps ≤ fullCap C e K d A b (RuntimeInputV9.n p) (RuntimeInputV9.m p) := by
  obtain ⟨opt,ow,C,e,K,d,hc,hw⟩ := RuntimeNativeCountedV12.growth_optimizer_counted
  obtain ⟨finishW,A,b,hf⟩ := RuntimeFinal.Counted.exists_finishW
  exact ⟨RuntimeStrong.run (RuntimeStrong.reduce FrankTardos.nativeCompress) opt,
    runW ow finishW,C,e,K,d,A,b,hc,runW_spec hc hw hf⟩

#print axioms native_full_counted
end PCTSP.RuntimeLPFree.Counted
