module

public import PCTSP.RuntimeQuotaSeparatorV10
public import PCTSP.RuntimeDiscountedOracleBoundsV10
public import PCTSP.RuntimeGraphBitsV9

@[expose] public section

namespace PCTSP.RuntimeQuotaSeparator
open Finset Model RuntimeGraphOps WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Turing.MultiTapeTM ComputableInPolyTime
open RuntimeDiscountedSeparator (rowEnc linearRowEnc Row LinearRow)
abbrev Params := RuntimeDirection.Params × List ℚ
abbrev paramsEnc := encProd RuntimeDirection.paramsEnc ratListEnc
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def base (p : Input) : Input := (RuntimeDiscountedSeparator.base p.1,p.2)

theorem linearRow_base (p : Input) (r : Row) : linearRow p r = linearRow (base p) r := by
  cases r <;> rfl

theorem rowCode_bound {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w q : Finset V → ℚ)
    (z : E → ℚ) (s : Finset V → ℚ) (b : ℚ) (hU : U.Nodup) (ht : Even T.card)
    (r : Row) (hr : separate (pack g v k T D U l w q z s b) = some r) :
    (rowEnc r).length ≤ 20+3*n+2*m+U.length := by
  rcases separate_spec g v k T D U l w q z s b hU ht with h|h|h|h|h|h|h|h
  · rw [h.1] at hr; contradiction
  · obtain ⟨e,he,_⟩ := h
    rw [he] at hr
    have hh := Option.some.inj hr
    subst r
    have hi := (k e).isLt
    simp [rowEnc,RuntimeOddCut.rowEnc,length_encSum,length_encProd,encUnary_apply,RuntimePrune.mask_length_enc,encBool]
    omega
  · obtain ⟨e,he,_⟩ := h
    rw [he] at hr
    have hh := Option.some.inj hr
    subst r
    have hi := (k e).isLt
    simp [rowEnc,RuntimeOddCut.rowEnc,length_encSum,length_encProd,encUnary_apply,RuntimePrune.mask_length_enc,encBool]
    omega
  · obtain ⟨S,hs,_,_⟩ := h
    rw [hs] at hr
    have hh := Option.some.inj hr
    subst r
    simp [rowEnc,RuntimeOddCut.rowEnc,length_encSum,length_encProd,encUnary_apply,RuntimePrune.mask_length_enc,encBool]
    omega
  · obtain ⟨i,hi,_⟩ := h
    rw [hi] at hr
    have hh := Option.some.inj hr
    subst r
    have hn := i.isLt
    simp [rowEnc,length_encSum,length_encProd,encUnary_apply]
    omega
  · obtain ⟨i,hi,_⟩ := h
    rw [hi] at hr
    have hh := Option.some.inj hr
    subst r
    have hn := i.isLt
    simp [rowEnc,length_encSum,length_encProd,encUnary_apply]
    omega
  · obtain ⟨i,hi,_⟩ := h
    rw [hi] at hr
    have hh := Option.some.inj hr
    subst r
    have hn := i.isLt
    simp [rowEnc,length_encSum,length_encProd,encUnary_apply]
    omega
  · rw [h.1] at hr
    have hh := Option.some.inj hr
    subst r
    simp [rowEnc,length_encSum,length_encProd,encUnary_apply]
    omega

/-- Uniform bit bound independent of the magnitudes of the queried point. -/
theorem rowBits :
    ∃ c d : ℕ, ∀ {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
      (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
      (T : Finset V) (D : Finset E) (U : List (Finset V)) (l : E → ℚ) (w q : Finset V → ℚ)
      (z : E → ℚ) (s : Finset V → ℚ) (b : ℚ), U.Nodup → Even T.card →
      ∀ row, separateLinear (pack g v k T D U l w q z s b) = some row →
      (linearRowEnc row).length ≤ c * (8*(paramsEnc (RuntimeDirection.pack g v k T D U l w,U.map q)).length+
        4*(encRat b).length+3*n+2*m+U.length+60)^d := by
  obtain ⟨c,d,hc⟩ := linearRow_time.polyBounded_length.exists_le
  refine ⟨c,d,?_⟩
  intro V E n m _ _ _ _ g v k T D U l w q z s b hU ht row h
  let p := pack g v k T D U l w q z s b
  change separateLinear p = some row at h
  cases hr : separate p with
  | none => simp [separateLinear,hr] at h
  | some r =>
    have hh : linearRow p r = row := by simpa [separateLinear,hr] using h
    rw [← hh,linearRow_base]
    have hbound := hc (base p,r)
    have hcode := rowCode_bound g v k T D U l w q z s b hU ht r hr
    have hlen : (encProd inputEnc rowEnc (base p,r)).length + 1 ≤
        8*(paramsEnc (RuntimeDirection.pack g v k T D U l w,U.map q)).length+
        4*(encRat b).length+3*n+2*m+U.length+60 := by
      change (encProd (encProd RuntimeDiscountedSeparator.inputEnc ratListEnc) rowEnc
        (((RuntimeDirection.pack g v k T D U l w,(([],[]),b)),U.map q),r)).length + 1 ≤ _
      simp [RuntimeDiscountedSeparator.inputEnc,length_encProd,RuntimeDiscountedSeparator.primalEnc,ratPairEnc,ratListEnc,paramsEnc]
      omega
    exact hbound.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d))

#print axioms rowBits
end PCTSP.RuntimeQuotaSeparator
