module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeProjectedSizeV13
public import PCTSP.RuntimeOrdinaryV13

@[expose] public section

/-! Agreement of the tape operations with the affine objective and one
projected update. The proof uses a single ordinary join for each query. -/
namespace PCTSP.RuntimeProjected
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDirection (Params paramsEnc)
open ProjectedBoxV12
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

open Finset Model
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (R : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "a₀" => RuntimeDirection.pack g v k T D R l w
local notation "U₀" => R.toFinset

def cell (p : Finset V → ℚ) (J : Finset E) : Cell := (R.map p,mask k J)

theorem priced_pack (hr : R.Nodup) (p : Finset V → ℚ) :
    priced a₀ (R.map p) = values k (ordinaryLen g l U₀ p) := by
  let z : RuntimeDirection.Input := (RuntimeDirection.pack g v k T D R l p,[])
  change RuntimeDirection.tariff z [] = _
  unfold RuntimeDirection.tariff
  change (List.range (netPack g v k).2.length).map _ = _
  rw [netPack_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  rw [k.symm_apply_apply]
  have hs : (List.range R.length).map (RuntimeDirection.tollTerm z [] (k e).val) =
      R.map (fun C => if e ∈ g.cut C then p C else 0) := by
    apply List.ext_getElem
    · simp
    intro j hj _
    simp only [List.length_map,List.length_range] at hj
    simp only [List.getElem_map,List.getElem_range,RuntimeDirection.tollTerm,z,RuntimeDirection.pack]
    rw [List.getD_eq_getElem _ _ (by simpa using hj : j < (R.map (mask v)).length),List.getElem_map,
      cutMask_mask,mask_get,List.getD_eq_getElem _ _ (by simpa using hj : j < (R.map p).length),List.getElem_map]
    simp [RuntimeDirection.heavy]
  change (values k l).getD (k e).val 0 +
    ((List.range (R.map (mask v)).length).map (RuntimeDirection.tollTerm z [] (k e).val)).sum = _
  rw [values_get,List.length_map,hs,RuntimeDirection.sum_regions _ _ hr]
  rfl

theorem objective_pack (hr : R.Nodup) (p : Finset V → ℚ) (J : Finset E) :
    objective a₀ (cell k R p J) = affine g l U₀ p (ind J) := by
  simp only [objective,cell]
  rw [priced_pack g v k T D R l w hr,maskedSum_mask,RuntimeDirection.sum_regions R p hr,
    affine_ordinary,cost_ind]
  rfl

theorem change_pack (hr : R.Nodup) (p : Finset V → ℚ) (J : Finset E) (b : ℕ) :
    change (a₀,b) (cell k R p J) = R.map (fun C =>
      ProjectedGradientV12.clip (w C) (p C + (2:ℚ)^b/(2*(M U₀ E : ℚ))*rates g (ind J) C)) := by
  simp only [change,rows_pack g v k T D R l w hr,List.toFinset_card_of_nodup hr]
  apply List.ext_getElem
  · simp
  intro j hj _
  simp only [List.length_map,List.length_range] at hj
  simp only [List.getElem_map,List.getElem_range,changeAt,cell,square_pack g v k T D R l w hr]
  simp only [RuntimeDirection.pack]
  rw [List.getD_eq_getElem _ _ (by simpa using hj : j < (R.map w).length),List.getElem_map,
    List.getD_eq_getElem _ _ (by simpa using hj : j < (R.map p).length),List.getElem_map,
    List.getD_eq_getElem _ _ (by simpa using hj : j < (R.map (mask v)).length),List.getElem_map,
    cutMask_mask,maskAnd_mask,maskCount_mask,rates,mass_ind]
  push_cast
  rfl

variable {f : Oracle} {o : OrdinaryOracle g T}

theorem query_pack (link : Linked g v k T D f o) (hr : R.Nodup) (hU : 0 < R.toFinset.card)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U₀, 0 ≤ w C)
    (p : Finset V → ℚ) (hp : ∀ C ∈ U₀, 0 ≤ p C ∧ p C ≤ w C)
    (hg : ∀ C ∈ U₀, Growth.Grid (2*M U₀ E) (p C)) :
    query f a₀ (R.map p) = cell k R p (priceSolve o l U₀ p) := by
  have he : f (ordinary a₀ (priced a₀ (R.map p))) = mask k (priceSolve o l U₀ p) := by
    rw [priced_pack g v k T D R l w hr]
    exact link _ (ordinaryLen_nn hl fun C hC => (hp C hC).1)
  simp only [query,he,ite_eq_left (cap_pack g v k T D R l w hr hU hw p _ hp hg)]
  rfl

end PCTSP.RuntimeProjected
