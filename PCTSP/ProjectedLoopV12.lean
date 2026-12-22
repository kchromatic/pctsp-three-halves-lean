module

public import PCTSP.ProjectedAlgorithmV12

@[expose] public section

/-! Functional, finite inner and outer loops for Appendix C, relative to
an ordinary minimum-weight T-join oracle. This is not a Turing-machine
time theorem. Each state stores the oracle answer to its current and
best price, so the step computes only one new oracle answer. -/
namespace PCTSP.ProjectedBoxV12
open Finset Model ProjectedGradientV12
set_option maxHeartbeats 150000
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
variable {l : E → ℚ} {p c : Finset V → ℚ} {Δ opt : ℚ}

structure OrdinaryOracle (g : Graph V E) (T : Finset V) where
  solve : (E → ℚ) → Finset E
  correct : ∀ a, (∀ e, 0 ≤ a e) → Join g T (solve a) ∧
    ∀ H, Join g T H → cost a (ind (solve a)) ≤ cost a (ind H)

def priceSolve (o : OrdinaryOracle g T) (l : E → ℚ) (U : Finset (Finset V))
    (p : Finset V → ℚ) := o.solve (ordinaryLen g l U p)

lemma priceSolve_correct (o : OrdinaryOracle g T) (hl : ∀ e, 0 ≤ l e)
    (hp : ∀ C ∈ U, 0 ≤ p C) :
    Join g T (priceSolve o l U p) ∧
      ∀ H, Join g T H → affine g l U p (ind (priceSolve o l U p)) ≤ affine g l U p (ind H) := by
  obtain ⟨hj,hm⟩ := o.correct _ (ordinaryLen_nn hl hp)
  refine ⟨hj,fun H hH => ?_⟩
  rw [affine_ordinary,affine_ordinary]
  exact sub_le_sub_right (hm H hH) _

structure PhaseState (V E : Type) where
  cur : Finset V → ℚ
  curJ : Finset E
  best : Finset V → ℚ
  bestJ : Finset E
  calls : ℕ

def phaseInit (o : OrdinaryOracle g T) (l : E → ℚ) (U : Finset (Finset V))
    (p : Finset V → ℚ) : PhaseState V E :=
  let J := priceSolve o l U p
  ⟨p,J,p,J,1⟩

def phaseStep (o : OrdinaryOracle g T) (l : E → ℚ) (U : Finset (Finset V))
    (c : Finset V → ℚ) (Δ : ℚ) (s : PhaseState V E) : PhaseState V E :=
  let q := fun C => clip (c C) (s.cur C + Δ/(2*(M U E : ℚ))*rates g (ind s.curJ) C)
  let J := priceSolve o l U q
  if affine g l U s.best (ind s.bestJ) ≤ affine g l U q (ind J) then
    ⟨q,J,q,J,s.calls+1⟩
  else ⟨q,J,s.best,s.bestJ,s.calls+1⟩

def phaseRun (o : OrdinaryOracle g T) (l : E → ℚ) (U : Finset (Finset V))
    (c : Finset V → ℚ) (Δ : ℚ) (p : Finset V → ℚ) : ℕ → PhaseState V E
  | 0 => phaseInit o l U p
  | n+1 => phaseStep o l U c Δ (phaseRun o l U c Δ p n)

def phase (o : OrdinaryOracle g T) (l : E → ℚ) (U : Finset (Finset V))
    (c : Finset V → ℚ) (Δ : ℚ) (p : Finset V → ℚ) : PhaseState V E :=
  phaseRun o l U c Δ p (N U E-1)

variable (o : OrdinaryOracle g T)
local notation "run" => phaseRun o l U c Δ p

lemma run_update (n : ℕ) (C : Finset V) :
    (run (n+1)).cur C = clip (c C) ((run n).cur C + Δ/(2*(M U E : ℚ))*rates g (ind (run n).curJ) C) := by
  simp only [phaseRun,phaseStep]
  split <;> rfl

lemma run_curJ (n : ℕ) : (run n).curJ = priceSolve o l U (run n).cur := by
  cases n with
  | zero => rfl
  | succ n => simp only [phaseRun,phaseStep]; split <;> rfl

lemma run_bestJ (n : ℕ) : (run n).bestJ = priceSolve o l U (run n).best := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [phaseRun,phaseStep]
    split
    · rfl
    · exact ih

lemma run_calls (n : ℕ) : (run n).calls = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [phaseRun,phaseStep]; split <;> simp [ih]

lemma run_cur_box (hp : ∀ C ∈ U, 0 ≤ p C ∧ p C ≤ c C) (n : ℕ) :
    ∀ C ∈ U, 0 ≤ (run n).cur C ∧ (run n).cur C ≤ c C := by
  intro C hC
  cases n with
  | zero => exact hp C hC
  | succ n => rw [run_update]; exact clip_box ((hp C hC).1.trans (hp C hC).2)

lemma run_best_box (hp : ∀ C ∈ U, 0 ≤ p C ∧ p C ≤ c C) (n : ℕ) :
    ∀ C ∈ U, 0 ≤ (run n).best C ∧ (run n).best C ≤ c C := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    intro C hC
    simp only [phaseRun,phaseStep]
    split
    · exact clip_box ((hp C hC).1.trans (hp C hC).2)
    · exact ih C hC

lemma run_best_max (n i : ℕ) (hi : i ≤ n) :
    affine g l U (run i).cur (ind (run i).curJ) ≤ affine g l U (run n).best (ind (run n).bestJ) := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i
            exact le_rfl
  | succ n ih =>
    by_cases h : i ≤ n
    · have hprev := ih h
      simp only [phaseRun,phaseStep]
      split
      · exact hprev.trans ‹_ ≤ _›
      · exact hprev
    · have hi' : i = n+1 := by omega
      subst i
      simp only [phaseRun,phaseStep]
      split
      · exact le_rfl
      · exact le_of_not_ge ‹¬ _ ≤ _›

theorem phase_calls (hr : 0 < U.card) :
    (phase o l U c Δ p).calls = N U E := by
  unfold phase
  rw [run_calls,Nat.sub_add_cancel (by have := N_pos (E := E) hr; omega)]

theorem phase_correct (hr : 0 < U.card) (hΔ : 0 < Δ)
    (hp : ∀ A ∈ U, 0 ≤ p A ∧ p A ≤ c A)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hl : ∀ e, 0 ≤ l e)
    (hf : Contraction.FreeInterior g U l)
    (hstart : ∀ J, Join g T J → opt-Δ ≤ affine g l U p (ind J))
    (hopt : ∀ J, Join g T J → opt ≤ score g l U c J) :
    let a := phase o l U c Δ p
    (∀ C ∈ U, 0 ≤ a.best C ∧ a.best C ≤ c C) ∧
    Join g T a.bestJ ∧
    (∀ H, Join g T H → affine g l U a.best (ind a.bestJ) ≤ affine g l U a.best (ind H)) ∧
    (∀ H, Join g T H → opt-Δ/2 ≤ affine g l U a.best (ind H)) := by
  dsimp only
  have hb := run_best_box (l := l) o (Δ := Δ) hp (N U E-1)
  have hc := priceSolve_correct (p := (phase o l U c Δ p).best) o hl (fun C hC => (hb C hC).1)
  have hsol : (phase o l U c Δ p).bestJ = priceSolve o l U (phase o l U c Δ p).best :=
    run_bestJ o _
  have hx : ∀ i, Join g T (run i).curJ := by
    intro i
    rw [run_curJ]
    exact (priceSolve_correct o hl (fun C hC => (run_cur_box (l := l) o (Δ := Δ) hp i C hC).1)).1
  obtain ⟨i,hi,hle⟩ := phase_halves hr hΔ hp lam ht hl hf hstart hopt
    (fun i => (run i).cur) (fun i => (run i).curJ) (fun C _ => rfl)
    (fun i _ => hx i) (fun i _ C _ => run_update o i C)
  have hmax := run_best_max (g := g) (U := U) (l := l) (p := p) (c := c) (Δ := Δ) o
    (N U E-1) i (by omega)
  change affine g l U (run i).cur (ind (run i).curJ) ≤
    affine g l U (phase o l U c Δ p).best (ind (phase o l U c Δ p).bestJ) at hmax
  rw [hsol] at hmax
  exact ⟨hb,by rw [hsol]; exact hc.1,fun H hH => by rw [hsol]; exact hc.2 H hH,
    fun H hH => hle.trans (hmax.trans (hc.2 H hH))⟩

end PCTSP.ProjectedBoxV12
