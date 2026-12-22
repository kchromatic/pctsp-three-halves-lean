module

public import PCTSP.DiscountedStepsV6
public import PCTSP.EpigraphV6
public import PCTSP.JoinSolverV6

@[expose] public section

namespace PCTSP.ExecutableLoopV6
open Finset Model Interpolation DiscountedV6
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
    {l : E → ℚ} {w : Finset V → ℚ}

def DirectionRule (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (pick : (E → ℚ) → Finset E) : Prop :=
  ∀ z, admissible g T z →
    direction g T l U (canonicalHeavy g U z) w z (pick z) ∧ Minimal g T (pick z)

/-- Deterministic control flow, recording the number of direction calls. -/
def roundWith (g : Graph V E) (U : Finset (Finset V)) (pick : (E → ℚ) → Finset E) :
    ℕ → (E → ℚ) → Option (ℕ × Finset E)
  | 0, _ => none
  | k+1, z =>
    let J := pick z
    let t := stopTime g U z J
    if t = 1 then some (1, J)
    else (roundWith g U pick k (mix z (ind J) t)).map (fun r => (r.1+1,r.2))

theorem roundWith_spec {pick : (E → ℚ) → Finset E} (rule : DirectionRule g T l U w pick)
    (ht : ∀ C ∈ U, Disjoint T C) (hw : ∀ C ∈ U, 0 ≤ w C)
    (fuel : ℕ) {z : E → ℚ} (hz : admissible g T z)
    (hfuel : U.card - (low g U z).card < fuel) :
    ∃ n J, roundWith g U pick fuel z = some (n,J) ∧
      ExactExecution g T l U w z n J ∧ n ≤ fuel := by
  induction fuel generalizing z with
  | zero => omega
  | succ k ih =>
    obtain ⟨hd,hm⟩ := rule z hz
    obtain ⟨_,hbound,hfeas,_,hprogress⟩ := stopTime_guarantee hd hz ht hw
    by_cases h : stopTime g U z (pick z) = 1
    · exact ⟨1,pick z,by simp [roundWith,h],.finish hd hm h,by omega⟩
    · have hlt : stopTime g U z (pick z) < 1 := lt_of_le_of_ne hbound h
      have hinc := card_lt_card (hprogress.resolve_left h)
      have hcard : (low g U (mix z (ind (pick z)) (stopTime g U z (pick z)))).card ≤ U.card :=
        card_filter_le _ _
      have hnext : U.card - (low g U (mix z (ind (pick z)) (stopTime g U z (pick z)))).card < k := by omega
      obtain ⟨n,J,he,hrest,hn⟩ := ih hfeas hnext
      refine ⟨n+1,J,?_,.step hd hm hlt hrest, Nat.succ_le_succ hn⟩
      simp [roundWith,h,he]

/-- The natural fuel bound ensures successful rounding of each feasible input. -/
def solve (g : Graph V E) (U : Finset (Finset V)) (pick : (E → ℚ) → Finset E)
    (z : E → ℚ) : Option (ℕ × Finset E) :=
  roundWith g U pick (U.card + 1) (TwinStep.clip z)

theorem solve_spec {pick : (E → ℚ) → Finset E} (rule : DirectionRule g T l U w pick)
    (ht : ∀ C ∈ U, Disjoint T C) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    {z : E → ℚ} (hz : EJ.Feas g T z) :
    ∃ n J, solve g U pick z = some (n,J) ∧
      ExactExecution g T l U w (TwinStep.clip z) n J ∧
      Join g T J ∧ Minimal g T J ∧ score g l U w J ≤ energy g l U w z ∧ n ≤ U.card + 1 := by
  have hc := TwinStep.clip_admissible hz
  obtain ⟨n,J,he,hex,hn⟩ := roundWith_spec rule ht hw (U.card+1) hc (by omega)
  obtain ⟨hj,hm,hcost,_⟩ := hex.guarantee ht hw hc
  exact ⟨n,J,he,hex,hj,hm,hcost.trans (TwinStep.clip_energy _ _ hl hw),hn⟩

/-- Composes an exact epigraph optimizer and a direction oracle, without
searching over integral joins. -/
theorem solve_optimal {pick : (E → ℚ) → Finset E} (rule : DirectionRule g T l U w pick)
    (ht : ∀ C ∈ U, Disjoint T C) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    {z : E → ℚ} {s : Finset V → ℚ} (hopt : EpigraphV6.Optimal g T l U w z s) :
    ∃ n J, solve g U pick z = some (n,J) ∧
      ExactExecution g T l U w (TwinStep.clip z) n J ∧
      Best g T l U w J ∧ Minimal g T J ∧
      (∀ p, EJ.Feas g T p → score g l U w J ≤ energy g l U w p) ∧ n ≤ U.card + 1 := by
  have hz : EJ.Feas g T z := ⟨fun e => (hopt.1.1.1 e).1,hopt.1.1.2⟩
  obtain ⟨n,J,he,hex,hj,hm,hcost,hn⟩ := solve_spec rule ht hl hw hz
  obtain ⟨hb,huniform⟩ := hopt.rounded_best hl hw hj hcost
  exact ⟨n,J,he,hex,hb,hm,huniform,hn⟩

end PCTSP.ExecutableLoopV6
