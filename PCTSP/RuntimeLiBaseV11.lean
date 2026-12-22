module

public import PCTSP.LiBaseV11
public import PCTSP.RuntimeMixedCorrectV10

@[expose] public section

/-! Label-preserving native zero-terminal-cost instance and its decoder.
No assumptions about an auxiliary metric solver or precomputed optimal
PC-Phi-TSP solution are necessary. -/
namespace PCTSP.RuntimeLiBase
open Finset Model RoutingBase RuntimeGraphOps
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

abbrev Input := RuntimeInputV9.Input × Mask
abbrev inputEnc := encProd RuntimeInputV9.inputEnc maskEnc
abbrev Result := Bool × (Mask × List ℕ)
abbrev resultEnc := encProd encBool (encProd maskEnc RuntimeEuler.multiplicityEnc)

def terminalEdges (p : Input) : Mask := internalMask (RuntimeInputV9.rawNet p.1) p.2
def otherEdges (p : Input) : Mask := maskDiff (fullMask (RuntimeInputV9.m p.1)) (terminalEdges p)
def otherVertices (p : Input) : Mask := maskDiff (fullMask (RuntimeInputV9.n p.1)) p.2

def auxiliary (p : Input) : RuntimeInputV9.Input :=
  (p.1.1,(p.1.2.1,(maskedValues (otherEdges p) (RuntimeInputV9.costs p.1),
    maskedValues (otherVertices p) (RuntimeInputV9.prizes p.1))))

theorem terminalEdges_time : ComputableInPolyTime terminalEdges inputEnc maskEnc :=
  internalMask_time.comp ((RuntimeInputV9.rawNet_time.comp (fst _ _)).prod (snd _ _))
theorem otherEdges_time : ComputableInPolyTime otherEdges inputEnc maskEnc :=
  maskDiff_time.comp ((fullMask_time.comp (RuntimeInputV9.m_time.comp (fst _ _))).prod terminalEdges_time)
theorem otherVertices_time : ComputableInPolyTime otherVertices inputEnc maskEnc :=
  maskDiff_time.comp ((fullMask_time.comp (RuntimeInputV9.n_time.comp (fst _ _))).prod (snd _ _))
theorem auxiliary_time : ComputableInPolyTime auxiliary inputEnc RuntimeInputV9.inputEnc := by
  let p := fst RuntimeInputV9.inputEnc maskEnc
  exact p.fst'.prod (p.snd'.fst'.prod
    ((maskedValues_time.comp (otherEdges_time.prod (RuntimeInputV9.costs_time.comp p))).prod
      (maskedValues_time.comp (otherVertices_time.prod (RuntimeInputV9.prizes_time.comp p)))))

def retainCounts (s : Mask) (ns : List ℕ) : List ℕ :=
  (List.range s.length).map fun i => if s.getD i false then ns.getD i 0 else 0
theorem retainCounts_time : ComputableInPolyTime (fun z : Mask × List ℕ => retainCounts z.1 z.2)
    (encProd maskEnc RuntimeEuler.multiplicityEnc) RuntimeEuler.multiplicityEnc := by
  let x := fst (encProd maskEnc RuntimeEuler.multiplicityEnc) encUnary
  let i := snd (encProd maskEnc RuntimeEuler.multiplicityEnc) encUnary
  exact listTabulate ((length_list encBool).comp (fst _ _))
    ((listGetDWithInput x.fst' i false).ite (listGetDWithInput x.snd' i 0) (const 0))

def extract (p : Input) (o : RuntimePipeline.Output) : Result :=
  (o.1,(maskOr p.2 o.2.1,retainCounts (otherEdges p) o.2.2.1))
theorem extract_time : ComputableInPolyTime (fun z : Input × RuntimePipeline.Output => extract z.1 z.2)
    (encProd inputEnc RuntimePipeline.outputEnc) resultEnc := by
  let p := fst inputEnc RuntimePipeline.outputEnc
  let o := snd inputEnc RuntimePipeline.outputEnc
  exact o.fst'.prod ((maskOr_time.comp (p.snd'.prod o.snd'.fst')).prod
    (retainCounts_time.comp ((otherEdges_time.comp p).prod o.snd'.snd'.fst')))

def run (A : RuntimeInputV9.Input → RuntimePipeline.Output) (p : Input) : Result :=
  extract p (A (auxiliary p))
theorem run_time {A : RuntimeInputV9.Input → RuntimePipeline.Output}
    (ht : ComputableInPolyTime A RuntimeInputV9.inputEnc RuntimePipeline.outputEnc) :
    ComputableInPolyTime (run A) inputEnc resultEnc :=
  extract_time.comp (id'.prod (ht.comp auxiliary_time))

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
variable (ts : Finset (Fin (RuntimeInputV9.n p)))

theorem otherEdges_pack : otherEdges (p,mask v ts) = mask k ((univ : Finset E) \ internal g ts) := by
  unfold otherEdges terminalEdges
  rw [RuntimePreprocess.rawNet_netPack p h,internalMask_mask,fullMask_mask k,maskDiff_mask]
theorem otherVertices_pack : otherVertices (p,mask v ts) = mask v ((univ : Finset V) \ ts) := by
  unfold otherVertices
  rw [fullMask_mask v,maskDiff_mask]

theorem auxiliary_costs : RuntimeInputV9.costs (auxiliary (p,mask v ts)) = values k (auxCost g ts c) := by
  change maskedValues (otherEdges (p,mask v ts)) (RuntimeInputV9.costs p) = _
  rw [otherEdges_pack p h ts,RuntimeInputV9.costs_eq p h]
  change maskedValues _ (values k c) = _
  rw [maskedValues_values]
  congr 1
  funext e
  have hmem : e ∈ (univ : Finset E) \ internal g ts ↔ ¬ RoutingBase.interior g ts e := by
    simp [internal,RoutingBase.interior]
  simp only [hmem]
  by_cases he : RoutingBase.interior g ts e <;> simp [auxCost,he]
include h in
theorem auxiliary_prizes : RuntimeInputV9.prizes (auxiliary (p,mask v ts)) = values v (auxPrize ts π) := by
  change maskedValues (otherVertices (p,mask v ts)) (RuntimeInputV9.prizes p) = _
  rw [otherVertices_pack p ts,RuntimeInputV9.prizes_eq p h]
  change maskedValues _ (values v π) = _
  rw [maskedValues_values]
  congr 1
  funext e
  by_cases he : e ∈ ts <;> simp [auxPrize,he]

include h in
theorem auxiliary_valid : RuntimeInputV9.Valid (auxiliary (p,mask v ts)) := by
  refine ⟨h.root_lt,h.endpoints_lt,?_,?_,?_,?_⟩
  · rw [auxiliary_costs p h ts,values_length]
    rfl
  · rw [auxiliary_prizes p h ts,values_length]
    rfl
  · rw [auxiliary_costs p h ts]
    intro x hx
    obtain ⟨e,he⟩ := List.mem_ofFn.mp hx
    rw [← he]
    change 0 ≤ auxCost g ts c e
    unfold auxCost
    split <;> simp [RuntimeInputV9.typedCost_nonneg p h]
  · rw [auxiliary_prizes p h ts]
    intro x hx
    obtain ⟨z,hz⟩ := List.mem_ofFn.mp hx
    rw [← hz]
    change 0 ≤ auxPrize ts π z
    unfold auxPrize
    split <;> simp [RuntimeInputV9.typedPrize_nonneg p h]

theorem auxiliary_graph : RuntimeInputV9.typedGraph (auxiliary (p,mask v ts)) (auxiliary_valid p h ts) = g := rfl
theorem auxiliary_root : RuntimeInputV9.typedRoot (auxiliary (p,mask v ts)) (auxiliary_valid p h ts) = r := rfl

theorem auxiliary_typedCost : RuntimeInputV9.typedCost (auxiliary (p,mask v ts)) = auxCost g ts c := by
  funext e
  unfold RuntimeInputV9.typedCost
  rw [auxiliary_costs p h ts]
  exact values_get k (auxCost g ts c) e

include h in
theorem auxiliary_typedPrize : RuntimeInputV9.typedPrize (auxiliary (p,mask v ts)) = auxPrize ts π := by
  funext z
  unfold RuntimeInputV9.typedPrize
  rw [auxiliary_prizes p h ts]
  exact values_get v (auxPrize ts π) z

theorem retainCounts_pack (S : Finset E) (ns : E → ℕ) :
    retainCounts (mask k S) (RuntimeEuler.packN k ns) =
      RuntimeEuler.packN k (fun e => if e ∈ S then ns e else 0) := by
  unfold retainCounts RuntimeEuler.packN
  rw [mask_length,RuntimeInputV9.mapRange_eq_ofFn]
  congr 1
  funext i
  have hm := mask_get k S i
  change (mask k S).getD i.val false = decide (i ∈ S) at hm
  rw [hm]
  simp

theorem extract_pack (W : Finset V) (ns : E → ℕ)
    (route : ExecutableEulerV8.Route V E) :
    extract (p,mask v ts) (true,(mask v W,(RuntimeEuler.packN k ns,RuntimeEuler.packRoute v k route))) =
      (true,(mask v (ts ∪ W),RuntimeEuler.packN k (eraseInterior g ts ns))) := by
  unfold extract
  dsimp only
  rw [maskOr_mask,otherEdges_pack p h ts,retainCounts_pack p]
  congr 3
  funext e
  have hmem : e ∈ (univ : Finset E) \ internal g ts ↔ ¬ RoutingBase.interior g ts e := by
    simp [internal,RoutingBase.interior]
  simp only [hmem]
  by_cases he : RoutingBase.interior g ts e <;> simp [eraseInterior,he]

/-- The actual native base stage yields a partial solution of cost at most
rho times every feasible partial comparator. In particular it compares
to every full PC-Phi-TSP (and every prescribed-pair) solution. -/
theorem run_spec {ρ : ℚ} (hρ : 0 ≤ ρ)
    {A : RuntimeInputV9.Input → RuntimePipeline.Output}
    (hA : ∀ q (hq : RuntimeInputV9.Valid q), Connected (RuntimeInputV9.typedGraph q hq) →
      RuntimePipeline.Correct q hq (A q) ρ)
    (conn : Connected g) (hr : r ∈ ts) (hstar : rootStar g ts r) :
    ∃ (W : Finset V) (n : E → ℕ),
      run A (p,mask v ts) = (true,(mask v W,RuntimeEuler.packN k n)) ∧ Partial g ts W n ∧
        ∀ U m, Partial g ts U m → value c π W n ≤ ρ * value c π U m := by
  have hc := hA (auxiliary (p,mask v ts)) (auxiliary_valid p h ts) conn
  obtain ⟨W,n,route,hout,hw,hreal,_⟩ := hc
  change Finset V at W
  change E → ℕ at n
  change ExecutableEulerV8.Route V E at route
  change Walk g r r W n at hw
  refine ⟨ts ∪ W,eraseInterior g ts n,?_,eraseInterior_partial g ts hr hw,?_⟩
  · unfold run
    rw [hout.1]
    exact extract_pack p h ts W n route
  · intro U m hm
    rw [eraseInterior_value g ts c π W n]
    have hf := cmp_feasible g ts hr hstar hm
    have hc := RuntimeMixed.cast_feasible hf
    have hb := hreal _ _ hc
    rw [auxiliary_typedCost p h ts,auxiliary_typedPrize p h ts] at hb
    change (value (auxCost g ts c) (auxPrize ts π) W n : ℝ) ≤
      (ρ : ℝ) * realLP (auxCost g ts c) (auxPrize ts π) (fun z => (ind U z : ℝ))
        (fun e => (cmpVector g ts m e : ℝ)) at hb
    rw [RuntimeMixed.realLP_cast] at hb
    have hb' : value (auxCost g ts c) (auxPrize ts π) W n ≤
      ρ * lp (auxCost g ts c) (auxPrize ts π) (ind U) (cmpVector g ts m) := by
      exact_mod_cast hb
    exact hb'.trans (mul_le_mul_of_nonneg_left (cmp_cost_le g ts c π
      (RuntimeInputV9.typedCost_nonneg p h) U m hm.required) hρ)

end Semantics

/-- Unconditional native base stage at the manuscript's three-halves factor. -/
theorem uniform_three_halves : ∃ K : RuntimeJoinInput.KBound,
    ComputableInPolyTime (run (RuntimePipeline.run K)) inputEnc resultEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p),
        let g := RuntimeInputV9.typedGraph p h
        let r := RuntimeInputV9.typedRoot p h
        let c := RuntimeInputV9.typedCost p
        let π := RuntimeInputV9.typedPrize p
        ∀ ts : Finset (Fin (RuntimeInputV9.n p)), Connected g → r ∈ ts → rootStar g ts r →
          ∃ (W : Finset (Fin (RuntimeInputV9.n p))) (n : Fin (RuntimeInputV9.m p) → ℕ),
            run (RuntimePipeline.run K) (p,mask (Equiv.refl _) ts) =
              (true,(mask (Equiv.refl _) W,RuntimeEuler.packN (Equiv.refl _) n)) ∧
            Partial g ts W n ∧
            ∀ U m, Partial g ts U m → value c π W n ≤ (3/2) * value c π U m := by
  obtain ⟨K,hK,hA⟩ := RuntimePipeline.uniform_three_halves
  exact ⟨K,run_time hK,fun p h ts conn hr hs => run_spec p h ts (by norm_num) hA conn hr hs⟩

#print axioms run_time
#print axioms run_spec
#print axioms uniform_three_halves
end PCTSP.RuntimeLiBase
