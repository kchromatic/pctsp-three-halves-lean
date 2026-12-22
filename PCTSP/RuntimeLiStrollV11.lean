module

public import PCTSP.RuntimeLiBaseV11
public import PCTSP.LiStrollV11
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

/-! Native two-terminal repair: erase all zeroed terminal edges, then
restore the required boundary with at most one original s--t edge.
This gives an additive guarantee rho*OPT + c(s,t). -/
namespace PCTSP.RuntimeLiStroll
open Finset Model RoutingBase RuntimeGraphOps
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

abbrev Input := RuntimeInputV9.Input × (ℕ × ℕ)
abbrev inputEnc := encProd RuntimeInputV9.inputEnc (encProd encUnary encUnary)
abbrev Result := RuntimeLiBase.Result
abbrev resultEnc := RuntimeLiBase.resultEnc

def pairMask (p : Input) : Mask :=
  maskOr (singletonMask (RuntimeInputV9.n p.1) (RuntimeInputV9.root p.1))
    (singletonMask (RuntimeInputV9.n p.1) p.2.1)
def baseInput (p : Input) : RuntimeLiBase.Input := (p.1,pairMask p)
def erasedEdges (p : Input) : Mask :=
  maskAnd (RuntimeLiBase.terminalEdges (baseInput p))
    (cutMask (RuntimeInputV9.rawNet p.1) (singletonMask (RuntimeInputV9.n p.1) (RuntimeInputV9.root p.1)))

theorem pairMask_time : ComputableInPolyTime pairMask inputEnc maskEnc := by
  let p := fst RuntimeInputV9.inputEnc (encProd encUnary encUnary)
  let t := (snd RuntimeInputV9.inputEnc (encProd encUnary encUnary)).fst'
  let n := RuntimeInputV9.n_time.comp p
  let r := RuntimeInputV9.root_time.comp p
  exact maskOr_time.comp ((singletonMask_time.comp (n.prod r)).prod
    (singletonMask_time.comp (n.prod t)))
theorem baseInput_time : ComputableInPolyTime baseInput inputEnc RuntimeLiBase.inputEnc :=
  (fst _ _).prod pairMask_time
theorem erasedEdges_time : ComputableInPolyTime erasedEdges inputEnc maskEnc := by
  let p := fst RuntimeInputV9.inputEnc (encProd encUnary encUnary)
  exact maskAnd_time.comp ((RuntimeLiBase.terminalEdges_time.comp baseInput_time).prod
    (cutMask_time.comp ((RuntimeInputV9.rawNet_time.comp p).prod
      (singletonMask_time.comp ((RuntimeInputV9.n_time.comp p).prod (RuntimeInputV9.root_time.comp p))))))

def needsEdge (p : Input) (ns : List ℕ) : Bool :=
  decide ((RuntimeLiBase.retainCounts (erasedEdges p) ns).sum % 2 = 0)
theorem needsEdge_time : ComputableInPolyTime (fun z : Input × List ℕ => needsEdge z.1 z.2)
    (encProd inputEnc RuntimeEuler.multiplicityEnc) encBool :=
  (unary_mod' (unary_sum.comp (RuntimeLiBase.retainCounts_time.comp
    ((erasedEdges_time.comp (fst _ _)).prod (snd _ _)))) (const 2)).decide_eq' (const 0)

def bump (ns : List ℕ) (e : ℕ) (b : Bool) : List ℕ :=
  (List.range ns.length).map fun i => ns.getD i 0 + if b && decide (i = e) then 1 else 0
theorem bump_time : ComputableInPolyTime (fun z : List ℕ × (ℕ × Bool) => bump z.1 z.2.1 z.2.2)
    (encProd RuntimeEuler.multiplicityEnc (encProd encUnary encBool)) RuntimeEuler.multiplicityEnc := by
  let p := fst (encProd RuntimeEuler.multiplicityEnc (encProd encUnary encBool)) encUnary
  let i := snd (encProd RuntimeEuler.multiplicityEnc (encProd encUnary encBool)) encUnary
  let h := bool_and.comp (p.snd'.snd'.prod (i.decide_eq' p.snd'.fst'))
  exact listTabulate ((length_list encUnary).comp (fst _ _))
    (unary_add' (listGetDWithInput p.fst' i 0) (h.ite (const 1) (const 0)))

def extract (p : Input) (o : RuntimePipeline.Output) : Result :=
  let b := RuntimeLiBase.extract (baseInput p) o
  (b.1,(b.2.1,bump b.2.2 p.2.2 (needsEdge p o.2.2.1)))
theorem extract_time : ComputableInPolyTime (fun z : Input × RuntimePipeline.Output => extract z.1 z.2)
    (encProd inputEnc RuntimePipeline.outputEnc) resultEnc := by
  let p := fst inputEnc RuntimePipeline.outputEnc
  let o := snd inputEnc RuntimePipeline.outputEnc
  let b := RuntimeLiBase.extract_time.comp ((baseInput_time.comp p).prod o)
  exact b.fst'.prod (b.snd'.fst'.prod (bump_time.comp (b.snd'.snd'.prod
    (p.snd'.snd'.prod (needsEdge_time.comp (p.prod o.snd'.snd'.fst'))))))

def run (A : RuntimeInputV9.Input → RuntimePipeline.Output) (p : Input) : Result :=
  extract p (A (RuntimeLiBase.auxiliary (baseInput p)))
theorem run_time {A : RuntimeInputV9.Input → RuntimePipeline.Output}
    (ht : ComputableInPolyTime A RuntimeInputV9.inputEnc RuntimePipeline.outputEnc) :
    ComputableInPolyTime (run A) inputEnc resultEnc :=
  extract_time.comp (id'.prod (ht.comp (RuntimeLiBase.auxiliary_time.comp baseInput_time)))

section Semantics
variable (p : RuntimeInputV9.Input) (h : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "c" => RuntimeInputV9.typedCost p
local notation "π" => RuntimeInputV9.typedPrize p
local notation "v" => Equiv.refl V
local notation "k" => Equiv.refl E

include h in
theorem baseInput_pack (t : V) (e : E) :
    baseInput (p,(t.val,e.val)) = (p,mask v (terminalPair r t)) := by
  unfold baseInput pairMask
  change (p,maskOr (singletonMask (RuntimeInputV9.n p) (r).val)
    (singletonMask (RuntimeInputV9.n p) t.val)) = _
  rw [← show (v r).val = (r).val from rfl,← show (v t).val = t.val from rfl,
    singletonMask_mask,singletonMask_mask,maskOr_mask]
  congr 2

theorem erasedEdges_pack (t : V) (e : E) :
    erasedEdges (p,(t.val,e.val)) = mask k (pairEdges g r t) := by
  unfold erasedEdges
  rw [baseInput_pack p h t e]
  unfold RuntimeLiBase.terminalEdges
  change maskAnd (internalMask (RuntimeInputV9.rawNet p) (mask v (terminalPair r t)))
    (cutMask (RuntimeInputV9.rawNet p) (singletonMask (RuntimeInputV9.n p) (r).val)) = _
  rw [RuntimePreprocess.rawNet_netPack p h,← show (v r).val = (r).val from rfl,
    singletonMask_mask,cutMask_mask,internalMask_mask,maskAnd_mask]
  congr 1
  ext a
  simp [pairEdges,internal,RoutingBase.interior,and_comm,and_assoc]

theorem needsEdge_pack (t : V) (e : E) (ns : E → ℕ) :
    needsEdge (p,(t.val,e.val)) (RuntimeEuler.packN k ns) =
      decide (Even (erasedParity g r t ns)) := by
  unfold needsEdge
  rw [erasedEdges_pack p h t e,RuntimeLiBase.retainCounts_pack p]
  unfold RuntimeEuler.packN
  simp only [Function.comp_def,Equiv.refl_symm,Equiv.refl_apply,List.sum_ofFn,
    ← Nat.even_iff]
  congr 1
  unfold erasedParity
  change Even (∑ e : E, if e ∈ pairEdges g r t then ns e else 0) = _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem bump_pack (ns : E → ℕ) (e : E) (b : Bool) :
    bump (RuntimeEuler.packN k ns) e.val b =
      RuntimeEuler.packN k (ns + if b then unitEdge e else 0) := by
  unfold bump RuntimeEuler.packN
  rw [List.length_ofFn,RuntimeInputV9.mapRange_eq_ofFn]
  congr 1
  funext a
  have ha := RuntimeEuler.packN_get k ns a
  change (List.ofFn (ns ∘ ⇑(k).symm)).getD a.val 0 = ns a at ha
  rw [ha]
  simp only [Function.comp_def,Equiv.refl_symm,Equiv.refl_apply,Pi.add_apply]
  by_cases hb : b <;> by_cases he : a = e <;> simp_all [unitEdge,Fin.ext_iff]

theorem extract_pack (t : V) (e : E) (W : Finset V) (ns : E → ℕ)
    (route : ExecutableEulerV8.Route V E) :
    extract (p,(t.val,e.val))
      (true,(mask v W,(RuntimeEuler.packN k ns,RuntimeEuler.packRoute v k route))) =
      (true,(mask v (terminalPair r t ∪ W),RuntimeEuler.packN k (repaired g r t e ns))) := by
  unfold extract
  dsimp only
  rw [baseInput_pack p h,RuntimeLiBase.extract_pack p h,needsEdge_pack p h,bump_pack]
  congr 3
  unfold repaired
  by_cases hp : Even (erasedParity g r t ns) <;> simp [hp]

/-- Additive guarantee for the two-terminal repair, against every walk.
No claim of a general rho+epsilon result is made without a bound on c(s,t). -/
theorem run_spec {ρ : ℚ} (hρ : 0 ≤ ρ)
    {A : RuntimeInputV9.Input → RuntimePipeline.Output}
    (hA : ∀ q (hq : RuntimeInputV9.Valid q), Connected (RuntimeInputV9.typedGraph q hq) →
      RuntimePipeline.Correct q hq (A q) ρ)
    (conn : Connected g) (t : V) (e : E) (he : Adj g e r t) :
    ∃ (W : Finset V) (ns : E → ℕ),
      run A (p,(t.val,e.val)) = (true,(mask v W,RuntimeEuler.packN k ns)) ∧
        Walk g r t W ns ∧
        ∀ U m, Walk g r t U m → value c π W ns ≤ ρ * value c π U m + c e := by
  let ts := terminalPair r t
  have hA' := hA (RuntimeLiBase.auxiliary (p,mask v ts)) (RuntimeLiBase.auxiliary_valid p h ts) conn
  obtain ⟨W,ns,route,hout,hw,hreal,_⟩ := hA'
  change Finset V at W
  change E → ℕ at ns
  change ExecutableEulerV8.Route V E at route
  change Walk g r r W ns at hw
  refine ⟨ts ∪ W,repaired g r t e ns,?_,(Routing.stroll_iff he).mpr (repaired_stroll g r t hw he),?_⟩
  · unfold run
    rw [baseInput_pack p h]
    rw [hout.1]
    exact extract_pack p h t e W ns route
  · intro U m hm
    have hr : r ∈ ts := by simp [ts,terminalPair]
    have hstar : rootStar g ts r := by
      intro u hu hne
      simp [ts,terminalPair] at hu
      rcases hu with hu|rfl
      · exact (hne hu).elim
      · exact ⟨e,he⟩
    have hf := cmp_feasible g ts hr hstar (stroll_partial g r t hm)
    have hc := RuntimeMixed.cast_feasible hf
    have hb := hreal _ _ hc
    rw [RuntimeLiBase.auxiliary_typedCost p h ts,RuntimeLiBase.auxiliary_typedPrize p h ts] at hb
    change (value (auxCost g ts c) (auxPrize ts π) W ns : ℝ) ≤
      (ρ : ℝ) * realLP (auxCost g ts c) (auxPrize ts π) (fun z => (ind U z : ℝ))
        (fun e => (cmpVector g ts m e : ℝ)) at hb
    rw [RuntimeMixed.realLP_cast] at hb
    have hb' : value (auxCost g ts c) (auxPrize ts π) W ns ≤
        ρ * lp (auxCost g ts c) (auxPrize ts π) (ind U) (cmpVector g ts m) := by exact_mod_cast hb
    have hv := cmp_cost_le g ts c π (RuntimeInputV9.typedCost_nonneg p h) U m (stroll_partial g r t hm).required
    have hbound := hb'.trans (mul_le_mul_of_nonneg_left hv hρ)
    exact (repaired_cost g r t (W := W) (n := ns) (e₀ := e) c π (RuntimeInputV9.typedCost_nonneg p h e)).trans
      (add_le_add_left hbound _)

end Semantics

/-- Unconditional native additive three-halves stroll algorithm. -/
theorem uniform_three_halves : ∃ K : RuntimeJoinInput.KBound,
    ComputableInPolyTime (run (RuntimePipeline.run K)) inputEnc resultEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p),
        let g := RuntimeInputV9.typedGraph p h
        let r := RuntimeInputV9.typedRoot p h
        let c := RuntimeInputV9.typedCost p
        let π := RuntimeInputV9.typedPrize p
        ∀ (t : Fin (RuntimeInputV9.n p)) (e : Fin (RuntimeInputV9.m p)),
          Connected g → Adj g e r t →
          ∃ (W : Finset (Fin (RuntimeInputV9.n p))) (n : Fin (RuntimeInputV9.m p) → ℕ),
            run (RuntimePipeline.run K) (p,(t.val,e.val)) =
              (true,(mask (Equiv.refl _) W,RuntimeEuler.packN (Equiv.refl _) n)) ∧
            Walk g r t W n ∧
            ∀ U m, Walk g r t U m → value c π W n ≤ (3/2) * value c π U m + c e := by
  obtain ⟨K,hK,hA⟩ := RuntimePipeline.uniform_three_halves
  exact ⟨K,run_time hK,fun p h t e conn he => run_spec p h (by norm_num) hA conn t e he⟩

#print axioms run_time
#print axioms run_spec
#print axioms uniform_three_halves
end PCTSP.RuntimeLiStroll
