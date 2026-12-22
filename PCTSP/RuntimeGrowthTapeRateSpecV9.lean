module

public import PCTSP.RuntimeGrowthTapeSpecV9

@[expose] public section

namespace PCTSP.RuntimeGrowthTape
open Finset Growth WTAP.Frontier.Flow PCTSP.RuntimeGraphOps
open ExecutableGrowthV8
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)
variable (s : Run g Q flag c β) (rs : List (Finset V)) (hs : List Merge) (done : Bool)
variable (hr : rs.toFinset = s.f.fam) (hn : rs.Nodup)

def rate : Rates s := (orderedRates s (vertexOrder v) (vertexOrder_complete v)).val

theorem live_pack (C : Finset V) :
    (if live (packRow v s C) then (1:ℚ) else 0) = (rate v s).q.elapsed C := by
  unfold rate orderedRates
  simp [live,packRow]

theorem debit_pack (C : Finset V) :
    debit (packCurrent v e s rs hs done) (packRow v s C) =
      decide (C ∈ s.f.P ∧ Disjoint C Q) := by
  simp [debit,live,packCurrent,packInput,packRow,region,maskDisjoint_mask]

include hr hn in
theorem payChoice_pack (C : Finset V) :
    payChoice (packCurrent v e s rs hs done) (packRow v s C) =
      if C ∈ s.f.P ∧ Disjoint C Q then
        (Growth.payer s (vertexOrder v) C).map (fun a => (v a).val)
      else none := by
  rw [payChoice,debit_pack,payer_pack v e s rs hs done hr hn]
  simp
include hr hn in
theorem payChoice_rate (C : Finset V) (a : V) :
    (if payChoice (packCurrent v e s rs hs done) (packRow v s C) = some (v a).val then (1:ℚ) else 0) =
      (rate v s).q.pay C a := by
  rw [payChoice_pack v e s rs hs done hr hn]
  have h := (orderedRates s (vertexOrder v) (vertexOrder_complete v)).property C a
  change _ = (orderedRates s (vertexOrder v) (vertexOrder_complete v)).val.q.pay C a
  rw [h]
  unfold orderedPay
  by_cases hc : C ∈ s.f.P ∧ Disjoint C Q
  · rw [ite_eq_left hc,ite_eq_left hc]
    cases he : Growth.payer s (vertexOrder v) C with
    | none => simp
    | some b =>
      simp only [Option.map_some,Option.some.injEq,Fin.val_inj]
      simp [v.apply_eq_iff_eq]
  · simp [hc]

include hr hn in
theorem active_rate (C : Finset V) :
    (if active (packCurrent v e s rs hs done) (packRow v s C) then (1:ℚ) else 0) =
      (rate v s).q.grow C := by
  rw [active,payChoice_pack v e s rs hs done hr hn]
  simp only [live,packRow,region,packCurrent,packInput,maskDisjoint_mask]
  by_cases hc : C ∈ s.f.P
  · by_cases hd : Disjoint C Q
    · have h := (rate v s).q.paid C
      rw [ite_eq_left hd] at h
      rw [← h]
      have he (a : V) := (orderedRates s (vertexOrder v) (vertexOrder_complete v)).property C a
      change ∀ a : V, (rate v s).q.pay C a = _ at he
      simp_rw [he, orderedPay, ite_eq_left (And.intro hc hd)]
      cases z : Growth.payer s (vertexOrder v) C with
      | none => simp [hc,hd]
      | some a => simp [hc,hd]
    · by_cases hf : flag = false
      · rw [(rate v s).q.inactive hf C hd]
        simp [hc,hd,hf]
      · have ht : flag = true := by cases flag <;> simp_all
        have hpos := (rate v s).base ht C hc hd
        rw [((rate v s).binaryGrow C).resolve_left hpos.ne']
        simp [hc,hd,ht]
  · simp [hc,(rate v s).q.no_time C ((rate v s).support C hc)]

end PCTSP.RuntimeGrowthTape
