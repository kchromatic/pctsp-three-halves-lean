module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeLPFreeSpecV10

@[expose] public section

/-! Native exact reference optimizer for the LP-free algorithm. This is
an exhaustive deterministic implementation, not a polynomial-time
optimizer. Cardinality breaks ties so the result is inclusion minimal. -/
namespace PCTSP.RuntimeLPFree.Reference
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut RuntimeGraphOps
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

abbrev Params := RuntimeDirection.Params

def allMasks : ℕ → List Mask
  | 0 => [[]]
  | n+1 => (allMasks n).map (false :: ·) ++ (allMasks n).map (true :: ·)

theorem mem_allMasks (n : ℕ) (s : Mask) : s ∈ allMasks n ↔ s.length = n := by
  induction n generalizing s with
  | zero => simp [allMasks]
  | succ n ih =>
    cases s with
    | nil => simp [allMasks]
    | cons b s => cases b <;> simp [allMasks,ih]

theorem allMasks_length (n : ℕ) : (allMasks n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allMasks,ih,pow_succ,Nat.mul_two]

/-- Test the actual odd-degree bits, using singleton cuts. -/
def check (p : Params) (J : Mask) : Bool :=
  (List.range p.2.1.1).all fun i => decide
    (maskCount (maskAnd J (cutMask p.2.1 (singletonMask p.2.1.1 i))) % 2 =
      if p.1.1.getD i false then 1 else 0)

def toll (g : Net) (J : Mask) (x : Mask × ℚ) : ℚ :=
  x.2 * max ((maskCount (maskAnd J (cutMask g x.1)) : ℚ)-2) 0

def objective (p : Params) (J : Mask) : ℚ :=
  maskedSum J p.1.2.2.1 + ((p.2.2.zip p.1.2.2.2).map (toll p.2.1 J)).sum

def RankLE (p : Params) (A B : Mask) : Prop :=
  objective p A < objective p B ∨ (objective p A = objective p B ∧ maskCount A ≤ maskCount B)

instance (p : Params) (A B : Mask) : Decidable (RankLE p A B) := by unfold RankLE; infer_instance

namespace RankLE
theorem refl (p : Params) (A : Mask) : RankLE p A A := Or.inr ⟨rfl,le_rfl⟩
theorem total (p : Params) (A B : Mask) : RankLE p A B ∨ RankLE p B A := by
  rcases lt_trichotomy (objective p A) (objective p B) with h|h|h
  · exact .inl (.inl h)
  · rcases le_total (maskCount A) (maskCount B) with h'|h'
    · exact .inl (.inr ⟨h,h'⟩)
    · exact .inr (.inr ⟨h.symm,h'⟩)
  · exact .inr (.inl h)
theorem score_le {p : Params} {A B : Mask} (h : RankLE p A B) : objective p A ≤ objective p B :=
  h.elim le_of_lt (fun h => h.1.le)
theorem card_le {p : Params} {A B : Mask} (h : RankLE p A B) (he : objective p A = objective p B) :
    maskCount A ≤ maskCount B := h.elim (fun h => (h.ne he).elim) And.right
theorem trans {p : Params} {A B C : Mask} (h : RankLE p A B) (h' : RankLE p B C) : RankLE p A C := by
  rcases h with h | ⟨he,hc⟩
  · exact .inl (h.trans_le h'.score_le)
  rcases h' with h' | ⟨he',hc'⟩
  · exact .inl (he ▸ h')
  · exact .inr ⟨he.trans he',hc.trans hc'⟩
end RankLE

/-- Search over all masks in a fixed order. -/
def select (p : Params) : List Mask → Option Mask
  | [] => none
  | A::xs =>
    let t := select p xs
    if check p A then
      match t with
      | none => some A
      | some B => if RankLE p A B then some A else t
    else t

theorem select_spec (p : Params) (xs : List Mask) :
    match select p xs with
    | none => ∀ B ∈ xs, check p B = false
    | some A => A ∈ xs ∧ check p A = true ∧
        ∀ B ∈ xs, check p B = true → RankLE p A B := by
  induction xs with
  | nil => simp [select]
  | cons A xs ih =>
    rw [select]
    by_cases hA : check p A = true
    · rw [ite_eq_left hA]
      cases hsel : select p xs with
      | none =>
        simp only [hsel] at ih ⊢
        refine ⟨List.mem_cons_self ..,hA,fun B hB hb => ?_⟩
        rcases List.mem_cons.mp hB with h|h
        · subst B; exact RankLE.refl p A
        · rw [ih B h] at hb; contradiction
      | some K =>
        simp only [hsel] at ih ⊢
        by_cases hAK : RankLE p A K
        · rw [ite_eq_left hAK]
          refine ⟨List.mem_cons_self ..,hA,fun B hB hb => ?_⟩
          rcases List.mem_cons.mp hB with h|h
          · subst B; exact RankLE.refl p A
          · exact hAK.trans (ih.2.2 B h hb)
        · rw [ite_eq_right hAK]
          refine ⟨List.mem_cons_of_mem _ ih.1,ih.2.1,fun B hB hb => ?_⟩
          rcases List.mem_cons.mp hB with h|h
          · subst B
            exact (RankLE.total p A K).resolve_left hAK
          · exact ih.2.2 B h hb
    · rw [ite_eq_right hA]
      have hn : check p A = false := Bool.eq_false_iff.mpr hA
      cases hsel : select p xs with
      | none =>
        simp only [hsel] at ih ⊢
        intro B hB
        rcases List.mem_cons.mp hB with h|h
        · subst B; exact hn
        · exact ih B h
      | some K =>
        simp only [hsel] at ih ⊢
        refine ⟨List.mem_cons_of_mem _ ih.1,ih.2.1,fun B hB hb => ?_⟩
        rcases List.mem_cons.mp hB with h|h
        · subst B; rw [hn] at hb; contradiction
        · exact ih.2.2 B h hb

/-- Exponential reference implementation of the exact join optimizer. -/
def optimize (p : Params) : Bool × Mask :=
  match select p (allMasks p.2.1.2.length) with
  | none => (false,[])
  | some A => (true,A)

section Bridge
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {N M : ℕ} (g : Graph V E) (v : V ≃ Fin N) (k : E ≃ Fin M)
variable (T : Finset V) (D : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "p" => RuntimeDirection.pack g v k T D regions l w

private theorem cut_card (a : V) : (T ∩ {a}).card = if a ∈ T then 1 else 0 := by
  by_cases h : a ∈ T <;> simp [h]

theorem check_mask (J : Finset E) : check p (mask k J) = true ↔ Join g T J := by
  rw [← JoinSolverV6.joinCheck_spec]
  simp only [JoinSolverV6.joinCheck,decide_eq_true_eq,check,RuntimeDirection.pack,
    netPack_n,List.all_eq_true,List.mem_range]
  constructor
  · intro h a
    have hh := of_decide_eq_true (h (v a).val (v a).isLt)
    change maskCount (maskAnd (mask k J) (cutMask (netPack g v k) (singletonMask N (v a).val))) % 2 =
      (if (mask v T).getD (v a).val false then 1 else 0) at hh
    rw [singletonMask_mask v,cutMask_mask,maskAnd_mask,maskCount_mask,mask_get] at hh
    rw [cut_card T]
    by_cases hA : a ∈ T <;> simp [hA] at hh ⊢ <;> exact hh
  · intro h i hi
    obtain ⟨a,ha⟩ := v.surjective ⟨i,hi⟩
    have he := congrArg Fin.val ha
    change (v a).val = i at he
    apply decide_eq_true
    change maskCount (maskAnd (mask k J) (cutMask (netPack g v k) (singletonMask N i))) % 2 =
      (if (mask v T).getD i false then 1 else 0)
    rw [← he,singletonMask_mask v,cutMask_mask,maskAnd_mask,maskCount_mask,mask_get]
    have hh := h a
    rw [cut_card T] at hh
    by_cases hA : a ∈ T <;> simp [hA] at hh ⊢ <;> exact hh

private theorem toll_sum (J : Finset E) (xs : List (Finset V)) :
    (((xs.map (mask v)).zip (xs.map w)).map (toll (netPack g v k) (mask k J))).sum =
      (xs.map fun C => w C * max (mass (ind J) (g.cut C)-2) 0).sum := by
  induction xs with
  | nil => rfl
  | cons C Cs ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.sum_cons,ih,toll,cutMask_mask,maskAnd_mask,maskCount_mask,mass_ind]

theorem objective_mask (J : Finset E) (hr : regions.Nodup) :
    objective p (mask k J) = score g l regions.toFinset w J := by
  unfold objective RuntimeDirection.pack score
  dsimp only
  rw [maskedSum_mask,mass,toll_sum g v k w J,← List.sum_toFinset _ hr,cost_ind]

/-- Every length-correct raw mask has its exact typed interpretation. -/
theorem mask_unmask (s : Mask) (hs : s.length = M) : mask k (RuntimeOddCut.unmask k s) = s := by
  apply List.ext_getElem
  · simp [hs]
  · intro i hi hj
    have hi' : i < M := by simpa using hi
    obtain ⟨e,he⟩ := k.surjective ⟨i,hi'⟩
    have h := congrArg Fin.val he
    change (k e).val = i at h
    have hmem : e ∈ RuntimeOddCut.unmask k s ↔ s.getD i false = true := by
      simp [RuntimeOddCut.unmask,h]
    have hmask := mask_get k (RuntimeOddCut.unmask k s) e
    rw [h] at hmask
    rw [← List.getD_eq_getElem _ _ hi,← List.getD_eq_getElem _ _ hj,hmask]
    change decide (e ∈ RuntimeOddCut.unmask k s) = s.getD i false
    simp [hmem]

/-- The selected native mask is the typed globally cheapest minimal join. -/
theorem optimize_mask (hr : regions.Nodup) (hl : ∀ e, 0 ≤ l e)
    (hw : ∀ C ∈ regions.toFinset, 0 ≤ w C) (hex : ∃ J, Join g T J) :
    ∃ J, optimize p = (true,mask k J) ∧ Best g T l regions.toFinset w J ∧ Minimal g T J := by
  have hsel := select_spec p (allMasks M)
  have hs : (netPack g v k).2.length = M := netPack_length ..
  cases he : select p (allMasks M) with
  | none =>
    rw [he] at hsel
    obtain ⟨J,hJ⟩ := hex
    have ha := hsel (mask k J) ((mem_allMasks _ _).mpr (mask_length k J))
    rw [(check_mask g v k T D regions l w J).mpr hJ] at ha
    contradiction
  | some A =>
    rw [he] at hsel
    let J := RuntimeOddCut.unmask k A
    have hA : mask k J = A := mask_unmask k A ((mem_allMasks _ _).mp hsel.1)
    have hj : Join g T J := (check_mask g v k T D regions l w J).mp (by rw [hA]; exact hsel.2.1)
    refine ⟨J,?_,⟨hj,?_⟩,?_⟩
    · unfold optimize RuntimeDirection.pack
      dsimp only
      change (match select p (allMasks (netPack g v k).2.length) with
          | none => (false,[])
          | some A => (true,A)) = (true,mask k J)
      rw [hs,he,hA]
    · intro B hB
      have hle := (hsel.2.2 (mask k B) ((mem_allMasks _ _).mpr (mask_length k B))
        ((check_mask g v k T D regions l w B).mpr hB)).score_le
      rw [← hA,objective_mask g v k T D regions l w J hr,objective_mask g v k T D regions l w B hr] at hle
      exact hle
    · intro B hBJ hB
      have rnk := hsel.2.2 (mask k B) ((mem_allMasks _ _).mpr (mask_length k B))
        ((check_mask g v k T D regions l w B).mpr hB)
      have hle := score_mono (g := g) hl hw hBJ
      have hl' : objective p (mask k B) ≤ objective p A := by
        rw [← hA,objective_mask g v k T D regions l w J hr,objective_mask g v k T D regions l w B hr]
        exact hle
      have hcard := rnk.card_le (le_antisymm rnk.score_le hl')
      rw [← hA,maskCount_mask,maskCount_mask] at hcard
      exact eq_of_subset_of_card_le hBJ hcard

end Bridge

/-- Unconditional semantic specification of the exponential optimizer.
Its comparison with all fractional joins follows from the discounted
rounding theorem, not from an unverified integrality assertion. -/
theorem optimize_correct : OptimizerCorrect optimize := by
  intro V E _ _ _ _ N M g v k T regions l w R f _ hfam hq ht hl0 hl hw hr hex
  have hlam := fun (A : Finset V) (ha : A ∈ regions.toFinset) (C : Finset V) (hc : C ∈ regions.toFinset) =>
    f.laminar A (hfam ha) C (hfam hc)
  have hfree := f.free hfam hq hl0
  obtain ⟨z,hz⟩ := hex
  obtain ⟨_,J,_,hJ,_,_,_⟩ := DiscountedV6.exact_rounding hlam ht hfree hl hw hz
  obtain ⟨K,hK,hbest,hmin⟩ := optimize_mask g v k T f.D regions l w hr hl hw ⟨J,hJ⟩
  refine ⟨K,hK,hbest.1,hmin,fun q hq' => ?_⟩
  obtain ⟨_,L,_,hL,_,hval,_⟩ := DiscountedV6.exact_rounding hlam ht hfree hl hw hq'
  exact (hbest.2 L hL).trans hval

/-- A fully executable (but exponential) LP-free reference algorithm
with an unconditional approximation proof. -/
theorem run_reference_spec (p : Input) (h : RuntimeInputV9.Valid p)
    (conn : Connected (RuntimeInputV9.typedGraph p h)) :
    RuntimePipeline.Correct p h (run optimize p) (3/2) := run_spec p h optimize_correct conn

#print axioms optimize_correct
#print axioms run_reference_spec
end PCTSP.RuntimeLPFree.Reference
