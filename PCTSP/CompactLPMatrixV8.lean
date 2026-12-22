module

public import PCTSP.CompactLPSolverV8

@[expose] public section

namespace PCTSP.CompactLPSolverV8
open Finset

section ClearDenominators
variable {K L : Type} [Fintype L] [DecidableEq L]

/-- Row-wise rational denominator clearing by multiplication, never a
search over rationals or factorization. -/
def scale (a : L → ℚ) : ℕ := ∏ j, (a j).den

def intEntry (a : L → ℚ) (j : L) : ℤ :=
  (a j).num * ∏ k ∈ univ.erase j, ((a k).den : ℤ)

omit [DecidableEq L] in
theorem scale_pos (a : L → ℚ) : 0 < scale a :=
  prod_pos fun j _ => (a j).pos

theorem intEntry_cast (a : L → ℚ) (j : L) :
    (intEntry a j : ℚ) = (scale a : ℚ) * a j := by
  unfold intEntry scale
  rw [← mul_prod_erase univ (fun j => (a j).den) (mem_univ j)]
  push_cast
  have hh : ((a j).num : ℚ) = ((a j).den : ℚ) * a j := by
    have hh := (div_eq_iff (by exact_mod_cast (a j).pos.ne' : ((a j).den : ℚ) ≠ 0)).mp (a j).num_div_den
    rw [mul_comm]; exact hh
  rw [hh]
  ring

/-- If the binary lengths of all rational row numerators and denominators
are bounded by k+1, the cleared signed integer has magnitude at most
2^(k·number of entries). -/
theorem intEntry_bits (a : L → ℚ) (k : ℕ)
    (hn : ∀ j, (a j).num.natAbs ≤ 2^k) (hd : ∀ j, (a j).den ≤ 2^k)
    (j : L) : (intEntry a j).natAbs ≤ 2^(k * Fintype.card L) := by
  have hp : (∏ i ∈ univ.erase j, (a i).den) ≤ (2^k)^((univ.erase j : Finset L).card) := by
    calc
      _ ≤ ∏ i ∈ univ.erase j, 2^k := prod_le_prod (fun i _ => hd i)
      _ = _ := by simp
  unfold intEntry
  have he : (∏ i ∈ univ.erase j, ((a i).den : ℤ)) = ((∏ i ∈ univ.erase j, (a i).den : ℕ) : ℤ) := by push_cast; rfl
  rw [he,Int.natAbs_mul,Int.natAbs_natCast]
  calc
    _ ≤ 2^k * (2^k)^((univ.erase j : Finset L).card) := Nat.mul_le_mul (hn j) hp
    _ = 2^(k * Fintype.card L) := by
      rw [← pow_succ',← pow_mul,card_erase_of_mem (mem_univ j)]
      congr
      simp only [card_univ]
      have h : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨j⟩
      omega

/-- Augment by a right-hand-side column before row denominator clearing,
so the entire affine equation is multiplied by the same positive factor. -/
def augmented (A : K → L → ℚ) (b : K → ℚ) (i : K) : Option L → ℚ
  | none => b i
  | some j => A i j

def intA (A : K → L → ℚ) (b : K → ℚ) (i : K) (j : L) : ℤ :=
  intEntry (augmented A b i) (some j)

def intB (A : K → L → ℚ) (b : K → ℚ) (i : K) : ℤ :=
  intEntry (augmented A b i) none

def IntValid (A : K → L → ℤ) (b : K → ℤ) (z : L → ℚ) : Prop :=
  (∀ j, 0 ≤ z j) ∧ ∀ i, ∑ j, (A i j : ℚ) * z j = b i

omit [DecidableEq L] in
theorem intValid_iff (A : K → L → ℤ) (b : K → ℤ) (z : L → ℚ) :
    IntValid A b z ↔ AffineValid (fun i j => A i j) (fun i => b i) z := Iff.rfl

theorem clear_iff (A : K → L → ℚ) (b : K → ℚ) (z : L → ℚ) :
    IntValid (intA A b) (intB A b) z ↔ AffineValid A b z := by
  unfold IntValid AffineValid
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  simp only [intA,intB,intEntry_cast,augmented,mul_assoc,← mul_sum,dot]
  exact ⟨fun h => (mul_left_cancel₀ (by exact_mod_cast (scale_pos (augmented A b i)).ne') h),
    fun h => by rw [h]⟩

theorem cleared_bits (A : K → L → ℚ) (b : K → ℚ) (k : ℕ)
    (hn : ∀ i j, (augmented A b i j).num.natAbs ≤ 2^k)
    (hd : ∀ i j, (augmented A b i j).den ≤ 2^k) :
    (∀ i j, (intA A b i j).natAbs ≤ 2^(k * (Fintype.card L+1))) ∧
    ∀ i, (intB A b i).natAbs ≤ 2^(k * (Fintype.card L+1)) := by
  constructor
  · intro i j
    simpa [intA] using intEntry_bits (augmented A b i) k (hn i) (hd i) (some j)
  · intro i
    simpa [intB] using intEntry_bits (augmented A b i) k (hn i) (hd i) none

end ClearDenominators

section Rooted
open Model CompactRootFlowV7
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] [Fintype E] in
instance rowDecV8 : DecidableEq (Row V E) := by
  letI : DecidableEq (V × (E × (Bool × Bool))) := inferInstance
  letI : DecidableEq (V × (V × Bool)) := inferInstance
  letI : DecidableEq ((V × (E × (Bool × Bool))) ⊕ (V × (V × Bool))) := inferInstance
  letI : DecidableEq (Bool ⊕ ((V × (E × (Bool × Bool))) ⊕ (V × (V × Bool)))) := inferInstance
  unfold Row
  infer_instance

def xcoord (z : Var V E → ℚ) (e : E) : ℚ := z (.inl e)
def ycoord (z : Var V E → ℚ) (v : V) : ℚ := z (.inr (.inl v))
def fcoord (z : Var V E → ℚ) (v : V) (e : E) (b : Bool) : ℚ := z (.inr (.inr (v,e,b)))

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem flatten_coords (z : Var V E → ℚ) :
    flatten (xcoord z) (ycoord z) (fcoord z) = z := by
  funext j; rcases j with e|v|⟨t,e,b⟩ <;> rfl

def obj (c : E → ℚ) (π : V → ℚ) : Var V E → ℚ
  | .inl e => c e
  | .inr (.inl v) => -π v
  | .inr (.inr _) => 0

def lpA (g : Graph V E) (r : V) := coefficient g r
def lpB : Row V E → ℚ := constant

theorem lpFeasible_iff {g : Graph V E} {r : V} {z : Var V E → ℚ} :
    Feasible (lpA g r) lpB z ↔ FeasibleFlow g r (xcoord z) (ycoord z) (fcoord z) := by
  rw [← matrix_iff,flatten_coords]
  rfl

omit [DecidableEq V] [DecidableEq E] in
theorem lp_obj (c : E → ℚ) (π : V → ℚ) (z : Var V E → ℚ) :
    Model.lp c π (ycoord z) (xcoord z) = (∑ v, π v) + dot (obj c π) z := by
  simp only [Model.lp,cost,dot,obj,Fintype.sum_sum_type,neg_mul,sum_neg_distrib,
    zero_mul,sum_const_zero,add_zero,xcoord,ycoord]
  have he : (∑ v, (1-z (.inr (.inl v)))*π v) = ∑ v, π v - ∑ v, π v*z (.inr (.inl v)) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro v _; ring
  rw [he]
  ring

theorem root_affine_exists (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    ∃ z, AffineValid (affineA (lpA g r) lpB (obj c π))
      (affineB lpB (obj c π)) z := by
  have ho := optimum_exists g r c π hc hp (rationalFlowExists_proved g r)
  obtain ⟨x,y,f,hf,hm⟩ := ho
  have hfeas : Feasible (lpA g r) lpB (flatten x y f) :=
    lpFeasible_iff.2 hf
  apply affine_exists _ _ _ ⟨_,hfeas⟩ ?_ ?_
  · refine ⟨dot (obj c π) (flatten x y f),fun z hz => ?_⟩
    have hh := hm (xcoord z) (ycoord z) (fcoord z) (lpFeasible_iff.mp hz)
    have he := lp_obj c π (flatten x y f)
    change Model.lp c π y x = _ at he
    rw [he,lp_obj] at hh
    linarith
  · intro z hz
    have hf' := lpFeasible_iff.mp hz
    rintro (e|v|⟨t,e,b⟩)
    · exact hf'.hx e
    · exact hf'.hy0 v
    · exact (hf'.flow t).nonneg e b

/-- Exact optimum and real comparison from any valid solution of the
primal-dual affine system. -/
theorem root_affine_correct {g : Graph V E} {r : V} {c : E → ℚ} {π : V → ℚ}
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v)
    (z : AffVar (Row V E) (Var V E) → ℚ)
    (h : AffineValid (affineA (lpA g r) lpB (obj c π)) (affineB lpB (obj c π)) z) :
    let p : Var V E → ℚ := fun j => z (.inl j)
    Model.Feasible g r (xcoord p) (ycoord p) ∧
      ∀ x' y', Model.RealFeasible g r x' y' →
        (Model.lp c π (ycoord p) (xcoord p) : ℝ) ≤ realLP c π y' x' := by
  let p : Var V E → ℚ := fun j => z (.inl j)
  have ho := affine_optimal _ _ _ z h
  have hf := lpFeasible_iff.mp ho.1
  apply optimal_transfer_real_proved hc hp hf
  intro x' y' f' hf'
  have hfeas : Feasible (lpA g r) lpB (flatten x' y' f') := lpFeasible_iff.2 hf'
  have hmin := ho.2 _ hfeas
  have he := lp_obj c π (flatten x' y' f')
  change Model.lp c π y' x' = _ at he
  rw [lp_obj, he]
  linarith

end Rooted
end PCTSP.CompactLPSolverV8
