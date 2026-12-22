module

public import PCTSP.ProjectedLoopV12

@[expose] public section

namespace PCTSP.ProjectedBoxV12
open Finset Model ProjectedGradientV12
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
variable {l : E → ℚ} {c : Finset V → ℚ} {opt : ℚ}

structure OuterState (V E : Type) where
  p : Finset V → ℚ
  J : Finset E
  gap : ℚ
  calls : ℕ

def outerStep (o : OrdinaryOracle g T) (l : E → ℚ) (U : Finset (Finset V))
    (c : Finset V → ℚ) (a : OuterState V E) : OuterState V E :=
  let b := phase o l U c a.gap a.p
  ⟨b.best,b.bestJ,a.gap/2,a.calls+b.calls⟩

def outerRun (o : OrdinaryOracle g T) (l : E → ℚ) (U : Finset (Finset V))
    (c : Finset V → ℚ) (δ : ℚ) : ℕ → OuterState V E
  | 0 => ⟨fun _ => 0,∅,δ,0⟩
  | n+1 => outerStep o l U c (outerRun o l U c δ n)

def solveValue (o : OrdinaryOracle g T) (l : E → ℚ) (U : Finset (Finset V))
    (c : Finset V → ℚ) (k : ℕ) : ℤ :=
  let a := outerRun o l U c ((2:ℚ)^k) (k+1)
  ⌈affine g l U a.p (ind a.J)⌉

variable (o : OrdinaryOracle g T) (δ : ℚ)
local notation "runO" => outerRun o l U c δ

lemma outer_gap (n : ℕ) : (runO n).gap = δ/(2:ℚ)^n := by
  induction n with
  | zero => simp [outerRun]
  | succ n ih =>
    change (runO n).gap/2 = _
    rw [ih,pow_succ]
    ring

lemma outer_calls (hr : 0 < U.card) (n : ℕ) :
    (runO n).calls = n*N U E := by
  induction n with
  | zero => simp [outerRun]
  | succ n ih =>
    change (runO n).calls + (phase o l U c (runO n).gap (runO n).p).calls = _
    rw [ih,phase_calls o hr]
    rw [Nat.add_mul,one_mul]

/-- All outer states maintain the gap and original box; every positive
iteration also stores an actual affine minimizer at its selected price. -/
theorem outer_invariant (hr : 0 < U.card) (hδ : 0 < δ)
    (hc : ∀ C ∈ U, 0 ≤ c C)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hl : ∀ e, 0 ≤ l e)
    (hf : Contraction.FreeInterior g U l)
    (hstart : ∀ J, Join g T J → opt-δ ≤ affine g l U (fun _ => 0) (ind J))
    (hopt : ∀ J, Join g T J → opt ≤ score g l U c J) (n : ℕ) :
    (∀ C ∈ U, 0 ≤ (runO n).p C ∧ (runO n).p C ≤ c C) ∧
    (∀ H, Join g T H → opt-(runO n).gap ≤ affine g l U (runO n).p (ind H)) ∧
    (0 < n → Join g T (runO n).J ∧
      ∀ H, Join g T H → affine g l U (runO n).p (ind (runO n).J) ≤ affine g l U (runO n).p (ind H)) := by
  induction n with
  | zero =>
    exact ⟨fun C hC => ⟨le_rfl,hc C hC⟩,hstart,fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    have hgap : 0 < (runO n).gap := by rw [outer_gap]; positivity
    obtain ⟨hb,hj,hm,hg⟩ := phase_correct o hr hgap ih.1 lam ht hl hf ih.2.1 hopt
    exact ⟨hb,hg,fun _ => ⟨hj,hm⟩⟩

/-- An executable outer recurrence relative to the ordinary oracle,
with exactly (k+1)N oracle calls in its phase loops, returns the exact
integer discounted optimum. The condition on 2^k is the certified
initial-gap bound. -/
theorem solveValue_correct (k : ℕ) (hr : 0 < U.card)
    (hinit : (Fintype.card E : ℚ)*(∑ C ∈ U, c C) ≤ (2:ℚ)^k)
    (hc : ∀ C ∈ U, 0 ≤ c C)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ C ∈ U, Disjoint T C) (hl : ∀ e, 0 ≤ l e)
    (hf : Contraction.FreeInterior g U l)
    {oVal : ℤ} {J₀ : Finset E} (hJ₀ : Join g T J₀)
    (hopt : ∀ J, Join g T J → (oVal : ℚ) ≤ score g l U c J)
    (hval : score g l U c J₀ = oVal) :
    solveValue o l U c k = oVal ∧
      (outerRun o l U c ((2:ℚ)^k) (k+1)).calls = (k+1)*N U E := by
  let a := outerRun o l U c ((2:ℚ)^k) (k+1)
  have hz : (∀ e : E, 0 ≤ ordinaryLen g l U (fun _ => 0) e) := ordinaryLen_nn hl (by simp)
  have hmin := (o.correct _ hz)
  have hlen : ordinaryLen g l U (fun _ => 0) = l := by
    funext e
    simp [ordinaryLen,Second.load]
  rw [hlen] at hmin
  have hstart := initial_gap hmin.2 (hopt _ hmin.1) hc
  have hstart' : ∀ J, Join g T J → (oVal : ℚ)-(2:ℚ)^k ≤ affine g l U (fun _ => 0) (ind J) :=
    fun J hj => (by linarith : (oVal : ℚ)-(2:ℚ)^k ≤ _).trans (hstart J hj)
  obtain ⟨hb,hg,hm⟩ := outer_invariant o ((2:ℚ)^k) hr (by positivity) hc lam ht hl hf hstart' hopt (k+1)
  obtain ⟨hj,hmin'⟩ := hm (by omega)
  have hgap : a.gap = 1/2 := by rw [outer_gap,halving_count]
  have hfin : a.gap < 1 := by rw [hgap]; norm_num
  exact ⟨exact_value hJ₀ hval hmin' (hg _ hj) hb hfin,outer_calls o _ hr _⟩

end PCTSP.ProjectedBoxV12
