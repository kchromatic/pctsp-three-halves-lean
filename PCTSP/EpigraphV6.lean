module

public import PCTSP.TwinRound
public import PCTSP.Eliminate

@[expose] public section

/-!
The epigraph linear program in v6, §6.2. Its variables are the clipped join
vector and explicit nonnegative toll slacks; an exact optimum followed by
rounding yields an optimal inclusion-minimal integral join.
-/
namespace PCTSP.EpigraphV6
open Finset Model Interpolation
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def slack (g : Graph V E) (z : E → ℚ) (C : Finset V) : ℚ :=
  max (mass z (g.cut C) - 2) 0

def Feasible (g : Graph V E) (T : Finset V) (U : Finset (Finset V))
    (z : E → ℚ) (s : Finset V → ℚ) : Prop :=
  admissible g T z ∧ ∀ C ∈ U, 0 ≤ s C ∧ s C ≤ Fintype.card E ∧ mass z (g.cut C) - 2 ≤ s C

def val (l : E → ℚ) (U : Finset (Finset V)) (w : Finset V → ℚ)
    (z : E → ℚ) (s : Finset V → ℚ) : ℚ :=
  cost l z + ∑ C ∈ U, w C * s C

def Optimal (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (z : E → ℚ) (s : Finset V → ℚ) : Prop :=
  Feasible g T U z s ∧ ∀ p t, Feasible g T U p t → val l U w z s ≤ val l U w p t

variable {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
    {z : E → ℚ} {s : Finset V → ℚ} {l : E → ℚ} {w : Finset V → ℚ}

omit [Fintype V] [DecidableEq E] in
theorem feasible_slack (hz : admissible g T z) : Feasible g T U z (slack g z) := by
  refine ⟨hz,fun C _ => ⟨le_max_right _ _,?_,le_max_left _ _⟩⟩
  apply max_le _ (Nat.cast_nonneg _)
  have he : mass z (g.cut C) ≤ (Fintype.card E : ℚ) := by
    calc
      mass z (g.cut C) ≤ ∑ _e ∈ g.cut C, (1 : ℚ) := sum_le_sum fun e _ => (hz.1 e).2
      _ ≤ _ := by simpa using (Nat.cast_le (α := ℚ)).mpr (card_le_univ (g.cut C))
  linarith

omit [Fintype V] [DecidableEq E] in
theorem val_slack : val l U w z (slack g z) = energy g l U w z := rfl

omit [Fintype V] [DecidableEq E] in
theorem energy_le (hf : Feasible g T U z s) (hw : ∀ C ∈ U, 0 ≤ w C) :
    energy g l U w z ≤ val l U w z s := by
  unfold energy val
  apply add_le_add_right
  apply sum_le_sum
  intro C hc
  obtain ⟨hn,_,h⟩ := hf.2 C hc
  exact mul_le_mul_of_nonneg_left (max_le h hn) (hw C hc)

omit [Fintype V] [DecidableEq E] in
theorem Optimal.energy_eq (h : Optimal g T l U w z s) (hw : ∀ C ∈ U, 0 ≤ w C) :
    val l U w z s = energy g l U w z :=
  le_antisymm (h.2 z (slack g z) (feasible_slack h.1.1)) (energy_le h.1 hw)

omit [Fintype V] [DecidableEq E] in
theorem Optimal.compare (h : Optimal g T l U w z s)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) {p : E → ℚ}
    (hp : EJ.Feas g T p) : energy g l U w z ≤ energy g l U w p := by
  exact (energy_le h.1 hw).trans ((h.2 (TwinStep.clip p) (slack g (TwinStep.clip p))
    (feasible_slack (TwinStep.clip_admissible hp))).trans (TwinStep.clip_energy g p hl hw))

omit [Fintype V] in
theorem Optimal.rounded_best {J : Finset E} (h : Optimal g T l U w z s)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (hj : Join g T J) (hb : score g l U w J ≤ energy g l U w z) :
    Best g T l U w J ∧ ∀ p, EJ.Feas g T p → score g l U w J ≤ energy g l U w p := by
  have hh : ∀ p, EJ.Feas g T p → score g l U w J ≤ energy g l U w p :=
    fun p hp => hb.trans (h.compare hl hw hp)
  refine ⟨⟨hj,fun H hH => ?_⟩,hh⟩
  exact hh (ind H) ⟨fun e => ((admissible_ind hH).1 e).1,(admissible_ind hH).2⟩

/-- After an exact epigraph optimum is found, the v6 rounding loop and
pruning return an optimal join forest. The loop bound does not count
the preceding LP solver. -/
theorem Optimal.round (h : Optimal g T l U w z s)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) :
    ∃ n J Q, Execution g T l U w (TwinStep.clip z) n J ∧ n ≤ U.card + 1 ∧ Q ⊆ J ∧
      Best g T l U w Q ∧ Minimal g T Q ∧
      ∀ p, EJ.Feas g T p → score g l U w Q ≤ energy g l U w p := by
  have hz : EJ.Feas g T z := ⟨fun e => (h.1.1.1 e).1,h.1.1.2⟩
  obtain ⟨n,J,he,hj,hb,hn⟩ := TwinStep.rounding lam ht hf hl hw hz
  obtain ⟨Q,hsub,hq,hm⟩ := TwinStep.cycle_prune hj
  obtain ⟨hbest,hall⟩ := h.rounded_best hl hw hq ((score_mono hl hw hsub).trans hb)
  exact ⟨n,J,Q,he,hn,hsub,hbest,hm,hall⟩

/-- An attained epigraph optimum is guaranteed by the rounding theorem
whenever the odd-cut LP is feasible. This proves existence, not an
implementation of separation-to-optimization. -/
theorem optimal_exists (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) (hz : EJ.Feas g T z) :
    ∃ p t, Optimal g T l U w p t := by
  obtain ⟨J,hJ,_,hall⟩ := TwinStep.uniform lam ht hf hl hw hz
  refine ⟨ind J,slack g (ind J),feasible_slack (admissible_ind hJ.1),?_⟩
  intro p t hp
  exact (hall p ⟨fun e => (hp.1.1 e).1,hp.1.2⟩).trans (energy_le hp hw)

namespace Linear
open Eliminate

abbrev Point (V E : Type) := E ⊕ Finset V → ℚ
def edge (q : Point V E) (e : E) := q (.inl e)
def aux (q : Point V E) (C : Finset V) := q (.inr C)

private theorem coord {I : Type} [Fintype I] (j : I) (a b : ℚ) :
    Poly (fun (x : I → ℚ) _ => 0 ≤ a * x j + b) := by
  classical
  refine Poly.row ⟨fun i => if i = j then a else 0,0,b⟩ (fun x t => ?_)
  simp [eval,ite_mul]

omit [DecidableEq E] in
private theorem oddrow (g : Graph V E) (S : Finset V) :
    Poly (fun (q : Point V E) _ => 1 ≤ mass (edge q) (g.cut S)) := by
  classical
  refine Poly.row ⟨Sum.elim (fun e => if e ∈ g.cut S then 1 else 0)
    (fun _ => 0),0,-1⟩ (fun q t => ?_)
  rw [eval,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,ite_mul,zero_mul,one_mul,sum_const_zero,
    add_zero,zero_add,← sum_filter,filter_mem_eq_inter,univ_inter]
  unfold mass edge
  constructor <;> intro h <;> linarith

omit [DecidableEq E] in
private theorem slackrow (g : Graph V E) (C : Finset V) :
    Poly (fun (q : Point V E) _ => mass (edge q) (g.cut C) - 2 ≤ aux q C) := by
  classical
  refine Poly.row ⟨Sum.elim (fun e => if e ∈ g.cut C then -1 else 0)
    (fun S => if S = C then 1 else 0),0,2⟩ (fun q t => ?_)
  rw [eval,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,ite_mul,zero_mul,one_mul,neg_mul,
    neg_one_mul,Finset.sum_ite_eq',mem_univ,ite_true,← sum_filter,sum_neg_distrib,
    filter_mem_eq_inter,univ_inter,add_zero,zero_add]
  unfold mass edge aux
  constructor <;> intro h <;> linarith

omit [DecidableEq E] in
theorem feasible (g : Graph V E) (T : Finset V) (U : Finset (Finset V)) :
    Poly (fun (q : Point V E) _ => Feasible g T U (edge q) (aux q)) := by
  have hx : Poly (fun (q : Point V E) _ => ∀ e, 0 ≤ edge q e ∧ edge q e ≤ 1) := by
    apply Poly.all
    intro e
    apply Poly.conj
    · simpa [edge] using coord (I := E ⊕ Finset V) (.inl e) 1 0
    · apply (coord (I := E ⊕ Finset V) (.inl e) (-1) 1).congr
      intro q t
      unfold edge
      constructor <;> intro h <;> linarith
  have hc : Poly (fun (q : Point V E) _ =>
      ∀ S, oddCut T S → 1 ≤ mass (edge q) (g.cut S)) := by
    apply Poly.all
    intro S
    exact (oddrow g S).imp
  have hs : Poly (fun (q : Point V E) _ => ∀ C ∈ U,
      0 ≤ aux q C ∧ aux q C ≤ (Fintype.card E : ℚ) ∧ mass (edge q) (g.cut C) - 2 ≤ aux q C) := by
    apply Poly.all
    intro C
    apply Poly.imp
    apply Poly.conj
    · simpa [aux] using coord (I := E ⊕ Finset V) (.inr C) 1 0
    · apply Poly.conj
      · apply (coord (I := E ⊕ Finset V) (.inr C) (-1) (Fintype.card E)).congr
        intro q t
        unfold aux
        constructor <;> intro h <;> linarith
      · exact slackrow g C
  exact ((hx.conj hc).conj hs).congr (fun _ _ => Iff.rfl)

omit [DecidableEq E] in
theorem objective (l : E → ℚ) (U : Finset (Finset V)) (w : Finset V → ℚ) :
    Poly (fun (q : Point V E) t => val l U w (edge q) (aux q) ≤ t) := by
  refine Poly.row ⟨Sum.elim (fun e => -l e) (fun C => if C ∈ U then -w C else 0),1,0⟩
    (fun q t => ?_)
  rw [eval,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,ite_mul,neg_mul,zero_mul,one_mul,add_zero,
    ← sum_filter,sum_neg_distrib,filter_mem_eq_inter,univ_inter]
  unfold val cost edge aux
  constructor <;> intro h <;> linarith

end Linear

open Eliminate in
omit [DecidableEq E] in
/-- The epigraph optimizer exists directly by rational linear inequality
elimination, independently of any integral join optimum or rounding. -/
theorem optimum_of_polyhedron (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (hz : EJ.Feas g T z) : ∃ p t, Optimal g T l U w p t := by
  let ep := fun (q : Linear.Point V E) t =>
    Feasible g T U (Linear.edge q) (Linear.aux q) ∧ val l U w (Linear.edge q) (Linear.aux q) ≤ t
  have he : Poly ep := (Linear.feasible g T U).conj (Linear.objective l U w)
  have init : ∃ t q, ep q t := by
    let p := TwinStep.clip z
    let s := slack g p
    let q : Linear.Point V E := Sum.elim p s
    exact ⟨val l U w p s,q,feasible_slack (TwinStep.clip_admissible hz),le_rfl⟩
  have hb : ∃ b, ∀ t, (∃ q, ep q t) → b ≤ t := by
    refine ⟨0,?_⟩
    rintro t ⟨q,hf,hval⟩
    apply le_trans _ hval
    apply add_nonneg
    · exact sum_nonneg fun e _ => mul_nonneg (hl e) (hf.1.1 e).1
    · exact sum_nonneg fun C hC => mul_nonneg (hw C hC) (hf.2 C hC).1
  obtain ⟨t,⟨q,hf,hval⟩,hmin⟩ := he.min init hb
  exact ⟨Linear.edge q,Linear.aux q,hf,fun p s hps =>
    hval.trans (hmin _ ⟨Sum.elim p s,hps,le_rfl⟩)⟩
end PCTSP.EpigraphV6
