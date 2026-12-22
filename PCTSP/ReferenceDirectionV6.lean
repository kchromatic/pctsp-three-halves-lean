module

public import PCTSP.ExecutableLoopV6

@[expose] public section

/-! A computable reference direction oracle, intentionally exponential.
It permits testing the actual interpolation code independently of an
external matching solver. -/
namespace PCTSP.ReferenceDirectionV6
open Finset Model Interpolation DiscountedV6 JoinSolverV6
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def directionCheck (g : Graph V E) (T : Finset V) (l : E → ℚ) (U H : Finset (Finset V))
    (w : Finset V → ℚ) (z : E → ℚ) (J : Finset E) : Bool :=
  joinCheck g T J && decide (H ⊆ U ∧ (∀ C ∈ H, 2 < mass z (g.cut C)) ∧
    (∀ C ∈ U, C ∉ H → mass (ind J) (g.cut C) ≤ 2) ∧
    cost (tariff g l H w) (ind J) ≤ cost (tariff g l H w) z)

theorem directionCheck_spec (g : Graph V E) (T : Finset V) (l : E → ℚ) (U H : Finset (Finset V))
    (w : Finset V → ℚ) (z : E → ℚ) (J : Finset E) :
    directionCheck g T l U H w z J = true ↔ direction g T l U H w z J := by
  simp only [directionCheck,Bool.and_eq_true,joinCheck_spec,decide_eq_true_eq,direction]

def scan (good : Finset E → Bool) : Finset E → List (Finset E) → Finset E
  | A, [] => A
  | A, B::xs => scan good (if good B = true ∧ B.card ≤ A.card then B else A) xs

omit [DecidableEq E] [Fintype E] in
theorem scan_spec (good : Finset E → Bool) (xs : List (Finset E)) {A : Finset E}
    (ha : good A = true) : good (scan good A xs) = true ∧ (scan good A xs).card ≤ A.card ∧
      ∀ B ∈ xs, good B = true → (scan good A xs).card ≤ B.card := by
  induction xs generalizing A with
  | nil => exact ⟨ha,le_rfl,by simp [scan]⟩
  | cons B rest ih =>
    by_cases h : good B = true ∧ B.card ≤ A.card
    · obtain ⟨hg,hc,hr⟩ := ih h.1
      simp only [scan,ite_eq_left h]
      refine ⟨hg,hc.trans h.2,?_⟩
      intro K hk hK
      rcases List.mem_cons.mp hk with h'|h'
      · simpa [h'] using hc
      · exact hr K h' hK
    · obtain ⟨hg,hc,hr⟩ := ih ha
      simp only [scan,ite_eq_right h]
      refine ⟨hg,hc,?_⟩
      intro K hk hK
      rcases List.mem_cons.mp hk with h'|h'
      · subst K
        exact hc.trans (le_of_not_ge (fun h' => h ⟨hK,h'⟩))
      · exact hr K h' hK

def choose (good : Finset E → Bool) (xs : List (Finset E)) : Finset E :=
  match xs.find? good with
  | none => ∅
  | some A => scan good A xs

omit [DecidableEq E] [Fintype E] in
theorem choose_spec (good : Finset E → Bool) (xs : List (Finset E))
    (hex : ∃ J ∈ xs, good J = true) : good (choose good xs) = true ∧
      ∀ B ∈ xs, good B = true → (choose good xs).card ≤ B.card := by
  have hn : xs.find? good ≠ none := by
    intro h
    obtain ⟨J,hJ,hg⟩ := hex
    exact List.find?_eq_none.mp h J hJ hg
  unfold choose
  cases h : xs.find? good with
  | none => exact (hn h).elim
  | some A =>
    have hg := List.find?_some h
    obtain ⟨h1,_,h2⟩ := scan_spec good xs hg
    exact ⟨h1,h2⟩

end PCTSP.ReferenceDirectionV6

namespace PCTSP.ReferenceDirectionV6
open Finset Model Interpolation DiscountedV6 JoinSolverV6
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Search all edge subsets in a fixed input order and select a valid
direction of minimum cardinality. -/
def pick (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (order : List E) (z : E → ℚ) : Finset E :=
  choose (directionCheck g T l U (canonicalHeavy g U z) w z) (candidates order)

theorem pick_spec (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (order : List E) (horder : ∀ e, e ∈ order)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) :
    ExecutableLoopV6.DirectionRule g T l U w (pick g T l U w order) := by
  intro z hz
  obtain ⟨J,dir⟩ := canonical_direction_exists lam ht hf hl hw hz
  let H := canonicalHeavy g U z
  let good := directionCheck g T l U H w z
  let xs := candidates order
  have hex : ∃ J ∈ xs, good J = true :=
    ⟨J, candidates_complete order (fun e _ => horder e),
      (directionCheck_spec g T l U H w z J).mpr dir⟩
  let Q := pick g T l U w order z
  obtain ⟨hgood,hmin⟩ := choose_spec good xs hex
  have hdir : direction g T l U H w z Q :=
    (directionCheck_spec g T l U H w z Q).mp hgood
  refine ⟨hdir, ?_⟩
  intro A hsub hj
  obtain ⟨_,hu,onC,offC,cheap⟩ := hdir
  have hd' : direction g T l U H w z A := by
    refine ⟨hj,hu,onC,?_,?_⟩
    · intro C hc hn
      apply le_trans _ (offC C hc hn)
      rw [mass_ind,mass_ind]
      exact_mod_cast card_le_card (inter_subset_inter hsub (Subset.refl (g.cut C)))
    · apply le_trans _ cheap
      rw [cost_ind,cost_ind]
      exact sum_le_sum_of_subset_of_nonneg hsub
        (fun e _ _ => TwinStep.tariff_nonneg hu hl hw e)
  exact eq_of_subset_of_card_le hsub
    (hmin A (candidates_complete order (fun e _ => horder e))
      ((directionCheck_spec g T l U H w z A).mpr hd'))

end PCTSP.ReferenceDirectionV6

namespace PCTSP.ReferenceDirectionV6
open Finset Model Interpolation DiscountedV6
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
    {l : E → ℚ} {w : Finset V → ℚ}

/-- Complete executable interpolation using the exponential reference
direction routine. Input requires an edge order, not a direction oracle. -/
def solve (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (order : List E) (z : E → ℚ) : Option (ℕ × Finset E) :=
  ExecutableLoopV6.solve g U (pick g T l U w order) z

theorem solve_spec (order : List E) (horder : ∀ e, e ∈ order)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) {z : E → ℚ} (hz : EJ.Feas g T z) :
    ∃ n J, solve g T l U w order z = some (n,J) ∧
      ExactExecution g T l U w (TwinStep.clip z) n J ∧
      Join g T J ∧ Minimal g T J ∧ score g l U w J ≤ energy g l U w z ∧ n ≤ U.card + 1 :=
  ExecutableLoopV6.solve_spec (pick_spec g T l U w order horder lam ht hf hl hw) ht hl hw hz

theorem solve_optimal (order : List E) (horder : ∀ e, e ∈ order)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    {z : E → ℚ} {s : Finset V → ℚ} (hopt : EpigraphV6.Optimal g T l U w z s) :
    ∃ n J, solve g T l U w order z = some (n,J) ∧
      ExactExecution g T l U w (TwinStep.clip z) n J ∧
      Best g T l U w J ∧ Minimal g T J ∧
      (∀ p, EJ.Feas g T p → score g l U w J ≤ energy g l U w p) ∧ n ≤ U.card + 1 :=
  ExecutableLoopV6.solve_optimal (pick_spec g T l U w order horder lam ht hf hl hw)
    ht hl hw hopt

end PCTSP.ReferenceDirectionV6
