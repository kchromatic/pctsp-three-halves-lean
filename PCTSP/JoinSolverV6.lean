module

public import PCTSP.CutParity
public import PCTSP.TwinRound

@[expose] public section

/-!
Executable deterministic reference solver for discounted joins. It is
intentionally exhaustive in the edge list, not the polynomial LP
algorithm. Join feasibility is checked only on singleton cuts.
The selected optimum uses cardinality as a secondary objective, ensuring
inclusion minimality without a separate cycle-cancellation pass.
-/
namespace PCTSP.JoinSolverV6
open Finset Model Interpolation
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Computable parity test; no enumeration of all vertex subsets. -/
def joinCheck (g : Graph V E) (T : Finset V) (J : Finset E) : Bool :=
  decide (∀ v : V, (J ∩ g.cut {v}).card % 2 = (T ∩ {v}).card % 2)

theorem joinCheck_spec (g : Graph V E) (T : Finset V) (J : Finset E) :
    joinCheck g T J = true ↔ Join g T J := by
  simp only [joinCheck,decide_eq_true_eq]
  constructor
  · exact Contraction.of_singletons
  · exact fun h v => h {v}

/-- Lexicographic comparison of score and cardinality. -/
def RankLE (q : Finset E → ℚ) (A B : Finset E) : Prop :=
  q A < q B ∨ (q A = q B ∧ A.card ≤ B.card)

instance (q : Finset E → ℚ) (A B : Finset E) : Decidable (RankLE q A B) := by
  unfold RankLE
  infer_instance

namespace RankLE
omit [DecidableEq E] [Fintype E] in
theorem refl (q : Finset E → ℚ) (A : Finset E) : RankLE q A A := Or.inr ⟨rfl,le_rfl⟩

omit [DecidableEq E] [Fintype E] in
theorem total (q : Finset E → ℚ) (A B : Finset E) : RankLE q A B ∨ RankLE q B A := by
  rcases lt_trichotomy (q A) (q B) with h|h|h
  · exact .inl (.inl h)
  · rcases le_total A.card B.card with h'|h'
    · exact .inl (.inr ⟨h,h'⟩)
    · exact .inr (.inr ⟨h.symm,h'⟩)
  · exact .inr (.inl h)

omit [DecidableEq E] [Fintype E] in
theorem score_le {q : Finset E → ℚ} {A B : Finset E} (h : RankLE q A B) : q A ≤ q B :=
  h.elim le_of_lt (fun h => h.1.le)

omit [DecidableEq E] [Fintype E] in
theorem card_le {q : Finset E → ℚ} {A B : Finset E} (h : RankLE q A B) (he : q A = q B) :
    A.card ≤ B.card := h.elim (fun h => (h.ne he).elim) And.right

omit [DecidableEq E] [Fintype E] in
theorem trans {q : Finset E → ℚ} {A B C : Finset E}
    (h : RankLE q A B) (h' : RankLE q B C) : RankLE q A C := by
  rcases h with h | ⟨he,hc⟩
  · exact .inl (h.trans_le h'.score_le)
  rcases h' with h' | ⟨he',hc'⟩
  · exact .inl (he ▸ h')
  · exact .inr ⟨he.trans he',hc.trans hc'⟩
end RankLE

def improve (g : Graph V E) (T : Finset V) (q : Finset E → ℚ) (A B : Finset E) : Finset E :=
  if joinCheck g T B = true ∧ RankLE q B A then B else A

theorem improve_spec (g : Graph V E) (T : Finset V) (q : Finset E → ℚ) {A B : Finset E}
    (ha : Join g T A) :
    Join g T (improve g T q A B) ∧ RankLE q (improve g T q A B) A ∧
      (Join g T B → RankLE q (improve g T q A B) B) := by
  unfold improve
  split
  · rename_i h
    exact ⟨(joinCheck_spec g T B).mp h.1,h.2,fun _ => RankLE.refl q B⟩
  · rename_i h
    refine ⟨ha,RankLE.refl q A,fun hb => ?_⟩
    exact (RankLE.total q A B).resolve_right (fun hr => h ⟨(joinCheck_spec g T B).mpr hb,hr⟩)

def search (g : Graph V E) (T : Finset V) (q : Finset E → ℚ) :
    Finset E → List (Finset E) → Finset E
  | A, [] => A
  | A, B::xs => search g T q (improve g T q A B) xs

theorem search_spec (g : Graph V E) (T : Finset V) (q : Finset E → ℚ)
    (xs : List (Finset E)) {A : Finset E} (ha : Join g T A) :
    Join g T (search g T q A xs) ∧ RankLE q (search g T q A xs) A ∧
      ∀ B ∈ xs, Join g T B → RankLE q (search g T q A xs) B := by
  induction xs generalizing A with
  | nil => exact ⟨ha,RankLE.refl q A,by simp [search]⟩
  | cons B rest ih =>
    obtain ⟨hnext,hbase,hcandidate⟩ := improve_spec g T q (B := B) ha
    obtain ⟨hjoin,hle,hrest⟩ := ih hnext
    refine ⟨hjoin,hle.trans hbase,?_⟩
    intro K hk hK
    rcases List.mem_cons.mp hk with h|h
    · subst K
      exact hle.trans (hcandidate hK)
    · exact hrest K h hK

/-- Generates all subsets of the caller's edge list in a fixed order. -/
def candidates : List E → List (Finset E)
  | [] => [∅]
  | e::xs => candidates xs ++ (candidates xs).map (fun H => insert e H)
omit [Fintype E] in
theorem candidates_complete (xs : List E) {J : Finset E} (h : ∀ e ∈ J, e ∈ xs) :
    J ∈ candidates xs := by
  induction xs generalizing J with
  | nil =>
    have he : J = ∅ := eq_empty_of_forall_notMem (fun e he => by simpa using h e he)
    simp [he,candidates]
  | cons e rest ih =>
    apply List.mem_append.mpr
    by_cases he : e ∈ J
    · right
      have hh : ∀ f ∈ J.erase e, f ∈ rest := by
        intro f hf
        exact (List.mem_cons.mp (h f (mem_of_mem_erase hf))).resolve_left (mem_erase.mp hf).1
      exact List.mem_map.mpr ⟨J.erase e,ih hh,insert_erase he⟩
    · left
      apply ih
      intro f hf
      exact (List.mem_cons.mp (h f hf)).resolve_left (fun hh => he (hh ▸ hf))

omit [Fintype E] in
theorem candidates_length (xs : List E) : (candidates xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    simp [candidates,pow_succ,ih,Nat.mul_two]

/-- Seed may be any valid join, e.g. the first growth tree. -/
def minimize (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (w : Finset V → ℚ) (seed : Finset E) (order : List E) : Finset E :=
  search g T (score g l U w) seed (candidates order)

theorem minimize_spec {g : Graph V E} {T : Finset V} {l : E → ℚ} {U : Finset (Finset V)}
    {w : Finset V → ℚ} {seed : Finset E} (hj : Join g T seed)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (order : List E) (horder : ∀ e, e ∈ order) :
    Best g T l U w (minimize g T l U w seed order) ∧
      Minimal g T (minimize g T l U w seed order) := by
  obtain ⟨hjoin,_,hbest⟩ := search_spec g T (score g l U w) (candidates order) hj
  let J := minimize g T l U w seed order
  have hb (H : Finset E) (hH : Join g T H) : RankLE (score g l U w) J H :=
    hbest H (candidates_complete order (fun e _ => horder e)) hH
  refine ⟨⟨hjoin,fun H hH => (hb H hH).score_le⟩,?_⟩
  intro H hsub hH
  apply eq_of_subset_of_card_le hsub
  have h := hb H hH
  exact h.card_le (le_antisymm h.score_le (score_mono hl hw hsub))

/-- The actual deterministic solver has the same uniform comparison
used by the main PCTSP theorem as its abstract optimum-selection step. -/
theorem minimize_uniform {g : Graph V E} {T : Finset V} {l : E → ℚ} {U : Finset (Finset V)}
    {w : Finset V → ℚ} {seed : Finset E} (hj : Join g T seed)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : Contraction.FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (order : List E) (horder : ∀ e, e ∈ order) :
    let J := minimize g T l U w seed order
    Best g T l U w J ∧ Minimal g T J ∧
      ∀ p, EJ.Feas g T p → score g l U w J ≤ energy g l U w p := by
  obtain ⟨hb,hm⟩ := minimize_spec hj hl hw order horder
  exact ⟨hb,hm,fun _ hp => TwinStep.best_le_fractional lam ht hf hl hw hb hp⟩

end PCTSP.JoinSolverV6
