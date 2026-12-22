module

public import PCTSP.RuntimeProjectedStepSpecV13

@[expose] public section

/-! Exact refinement for both loops, including the final unit-gap phase. -/
namespace PCTSP.RuntimeProjected
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDirection (Params paramsEnc)
open ProjectedBoxV12
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

open ProjectedGradientV12
open Finset Model
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (R : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "a₀" => RuntimeDirection.pack g v k T D R l w
local notation "U₀" => R.toFinset

variable {f : Oracle} {o : OrdinaryOracle g T}
variable (link : Linked g v k T D f o) (hr : R.Nodup) (hU : 0 < R.toFinset.card)
variable (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ R.toFinset, 0 ≤ w C)
variable (hwz : ∀ C ∈ R.toFinset, ∃ d : ℤ, w C = d)

def pairOf (s : PhaseState V E) : Pair :=
  (cell k R s.cur s.curJ,cell k R s.best s.bestJ)

include link hr hU hl hw in
theorem advance_pack (b : ℕ) (s : PhaseState V E)
    (hp : ∀ C ∈ U₀, 0 ≤ (phaseStep o l U₀ w ((2:ℚ)^b) s).cur C ∧
      (phaseStep o l U₀ w ((2:ℚ)^b) s).cur C ≤ w C)
    (hg : ∀ C ∈ U₀, Growth.Grid (2*M U₀ E) ((phaseStep o l U₀ w ((2:ℚ)^b) s).cur C)) :
    advance f (a₀,b) (pairOf k R s) = pairOf k R (phaseStep o l U₀ w ((2:ℚ)^b) s) := by
  let q := fun C => clip (w C) (s.cur C + (2:ℚ)^b/(2*(M U₀ E : ℚ))*rates g (ind s.curJ) C)
  have he : (phaseStep o l U₀ w ((2:ℚ)^b) s).cur = q := by
    simp only [phaseStep]
    split <;> rfl
  rw [he] at hp hg
  have hq := query_pack g v k T D R l w link hr hU hl hw q hp hg
  simp only [advance,pairOf,change_pack g v k T D R l w hr]
  rw [hq,objective_pack g v k T D R l w hr,objective_pack g v k T D R l w hr]
  unfold phaseStep
  dsimp only
  unfold q
  split <;> rfl

include link hr hU hl hw hwz in
theorem inner_pack (b : ℕ) (p : Finset V → ℚ)
    (hp : ∀ C ∈ U₀, 0 ≤ p C ∧ p C ≤ w C)
    (hg : ∀ C ∈ U₀, Growth.Grid (2*M U₀ E) (p C)) :
    inner f ((a₀,b),R.map p) = pairOf k R (phase o l U₀ w ((2:ℚ)^b) p) := by
  have hb : ∃ d : ℤ, (2:ℚ)^b = d := ⟨(2:ℤ)^b,by norm_cast⟩
  have h (i : ℕ) : (advance f (a₀,b))^[i] (beginPhase f ((a₀,b),R.map p)) =
      pairOf k R (phaseRun o l U₀ w ((2:ℚ)^b) p i) := by
    induction i with
    | zero =>
      simp only [Function.iterate_zero_apply,beginPhase,query_pack g v k T D R l w link hr hU hl hw p hp hg]
      rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,phaseRun]
      apply advance_pack g v k T D R l w link hr hU hl hw
      · exact run_cur_box (l := l) (Δ := (2:ℚ)^b) o hp (i+1)
      · exact (phase_lattice (l := l) o hU hb hwz hg (i+1)).1
  simp only [inner,rounds_pack g v k T D R l w hr]
  exact h _

theorem initial_pack (hr : R.Nodup) :
    initial a₀ = (cell k R (fun _ => 0) ∅,power U₀ E w) := by
  rw [initial,start_pack g v k T D R l w hr]
  have hz : mask k ∅ = List.replicate m false := by
    apply List.ext_getElem
    · simp
    intro i hi _
    simp [mask]
  simp [cell,rows,edges,RuntimeDirection.pack,hz]

include link hr hU hl hw hwz in
theorem outer_pack :
    let b := power U₀ E w
    let s := outerRun o l U₀ w ((2:ℚ)^b) (b+1)
    outer f a₀ = (cell k R s.p s.J,0) := by
  let b := power U₀ E w
  let s := outerRun o l U₀ w ((2:ℚ)^b)
  have h (i : ℕ) (hi : i ≤ b+1) :
      (nextPhase f a₀)^[i] (initial a₀) = (cell k R (s i).p (s i).J,b-i) ∧
      ∀ C ∈ U₀, 0 ≤ (s i).p C ∧ (s i).p C ≤ w C := by
    induction i with
    | zero => exact ⟨initial_pack g v k T D R l w hr,fun C hc => ⟨le_rfl,hw C hc⟩⟩
    | succ i ih =>
      obtain ⟨he,hp⟩ := ih (by omega)
      have hg := outer_lattice (l := l) o hU hwz b i (by omega)
      have hd : (s i).gap = (2:ℚ)^(b-i) := by
        unfold s
        rw [outer_gap,div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel (by omega : i ≤ b)]
      constructor
      · rw [Function.iterate_succ_apply',he]
        change ((inner f ((a₀,b-i),R.map (s i).p)).2,b-i-1) =
          (cell k R (phase o l U₀ w (s i).gap (s i).p).best
            (phase o l U₀ w (s i).gap (s i).p).bestJ,b-(i+1))
        rw [hd,inner_pack g v k T D R l w link hr hU hl hw hwz _ _ hp hg,Nat.sub_sub]
        rfl
      · exact run_best_box (l := l) (Δ := (s i).gap) o hp (N U₀ E - 1)
  simp only [outer,start_pack g v k T D R l w hr]
  simpa only [Nat.sub_eq_zero_of_le (Nat.le_succ b)] using (h (b+1) le_rfl).1

include link hr hl hw hwz in
theorem value_pack :
    value f a₀ = (valueRun o l U₀ w).1.toNat := by
  by_cases hu : U₀ = ∅
  · have he : f (ordinary a₀ (values k l)) = mask k (o.solve l) := link _ hl
    have hl' : (RuntimeDirection.pack g v k T D R l w).1.2.2.1 = values k l := rfl
    simp only [value,rows_pack g v k T D R l w hr,hu,card_empty,ite_true,hl',he,
      maskedSum_mask,valueRun,cost_ind]
    rfl
  · have hpos := card_pos.mpr (ne_empty_iff_nonempty.mp hu)
    simp only [value,rows_pack g v k T D R l w hr,ite_eq_right hpos.ne',
      outer_pack g v k T D R l w link hr hpos hl hw hwz,objective_pack g v k T D R l w hr,
      valueRun,ite_eq_right hu]
    rfl

end PCTSP.RuntimeProjected
