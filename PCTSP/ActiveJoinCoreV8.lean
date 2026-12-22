module

public import PCTSP.JoinBoxV7
public import PCTSP.JoinRayV7
public import PCTSP.JoinPruneV7

@[expose] public section

/-! Integer homogeneous representation of the odd-cut box.
The executable row interface stores only the rows returned by separation. -/
namespace PCTSP.ActiveJoin
open Finset Model

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- An odd-cut row comes with a proof of being odd, so every possible
output row of a correct separator is an actual inequality of the box. -/
inductive Row (T : Finset V) (E : Type) where
  | lower : E → Row T E
  | upper : E → Row T E
  | cut : (S : Finset V) → oddCut T S → Row T E

abbrev Point (E : Type) := ℤ × (E → ℤ)

variable {g : Graph V E} {T : Finset V}

/-- Integer row slack. -/
def eval (g : Graph V E) (x : Point E) : Row T E → ℤ
  | .lower e => x.2 e
  | .upper e => x.1 - x.2 e
  | .cut S _ => (∑ e ∈ g.cut S, x.2 e) - x.1

def next (x v : Point E) (b a : ℤ) : Point E :=
  (b*x.1-a*v.1,fun e => b*x.2 e-a*v.2 e)

def Valid (g : Graph V E) (T : Finset V) (x : Point E) : Prop :=
  ∀ r : Row T E, 0 ≤ eval g x r

def normalized (x : Point E) (e : E) : ℚ := (x.2 e : ℚ) / (x.1 : ℚ)

def reval (g : Graph V E) (x : E → ℚ) : Row T E → ℚ
  | .lower e => x e
  | .upper e => 1 - x e
  | .cut S _ => mass x (g.cut S) - 1

/-- Linear part of a row after the homogeneous scale is fixed. -/
def linear (g : Graph V E) : Row T E → (E → ℚ) →ₗ[ℚ] ℚ
  | .lower e => LinearMap.proj e
  | .upper e => -(LinearMap.proj e)
  | .cut S _ => ∑ e ∈ g.cut S, LinearMap.proj e

omit [Fintype V] [DecidableEq E] in
theorem eval_next (x v : Point E) (b a : ℤ) (r : Row T E) :
    eval g (next x v b a) r = b * eval g x r - a * eval g v r := by
  cases r with
  | lower e => rfl
  | upper e => simp [eval,next]; ring
  | cut S h => simp only [eval,next,sum_sub_distrib,← mul_sum]; ring

omit [Fintype V] [DecidableEq E] in
theorem eval_normalized (x : Point E) (hd : 0 < x.1) (r : Row T E) :
    (eval g x r : ℚ) = (x.1 : ℚ) * reval g (normalized x) r := by
  have hn : (x.1 : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have mul_norm (e : E) : (x.1 : ℚ) * normalized x e = (x.2 e : ℚ) := by
    unfold normalized
    rw [mul_comm,div_mul_cancel₀ _ hn]
  cases r with
  | lower e =>
    exact (mul_norm e).symm
  | upper e =>
    simp [eval,reval,mul_sub,mul_norm]
  | cut S h =>
    simp [eval,reval,mass,mul_sub,mul_sum,mul_norm]

omit [Fintype V] [DecidableEq E] in
theorem linear_sub (g : Graph V E) (r : Row T E) (x y : E → ℚ) :
    linear g r (x-y) = reval g x r - reval g y r := by
  cases r with
  | lower e => rfl
  | upper e => simp [linear,reval]
  | cut S h => simp [linear,reval,mass,sum_sub_distrib]

omit [Fintype V] [DecidableEq E] in
theorem linear_direction (g : Graph V E) (r : Row T E) (v : E → ℤ) :
    linear g r (fun e => (v e : ℚ)) = (eval g (0,v) r : ℚ) := by
  cases r <;> simp [eval,linear]

omit [Fintype V] [DecidableEq E] in
theorem valid_box {x : Point E} (hx : Valid g T x) (e : E) :
    0 ≤ x.2 e ∧ x.2 e ≤ x.1 := by
  have hl := hx (.lower e)
  have hu := hx (.upper e)
  simp [eval] at hl hu
  exact ⟨hl,hu⟩

omit [Fintype V] [DecidableEq E] in
theorem valid_norm {x : Point E} (hx : Valid g T x) (hd : 0 < x.1) :
    EJ.Feas g T (normalized x) ∧ ∀ e, normalized x e ≤ 1 := by
  have h (r : Row T E) : 0 ≤ reval g (normalized x) r := by
    have hh : (0 : ℚ) ≤ (eval g x r : ℚ) := by exact_mod_cast hx r
    rw [eval_normalized x hd r] at hh
    exact nonneg_of_mul_nonneg_right hh (by exact_mod_cast hd)
  refine ⟨⟨fun e => h (.lower e),?_⟩,?_⟩
  · intro S hs
    have hh := h (.cut S hs)
    simp [reval] at hh
    exact hh
  · intro e
    simpa [reval] using h (.upper e)

/-- Captures the correctness of a supplied exact separation routine.
No computational complexity is built into this semantic contract. -/
def Sep (g : Graph V E) (T : Finset V) (sep : Point E → Option (Row T E)) : Prop :=
  (∀ x, sep x = none → Valid g T x) ∧
  ∀ x r, sep x = some r → eval g x r < 0

omit [Fintype V] [DecidableEq E] in
theorem sep_accept {sep : Point E → Option (Row T E)} (hs : Sep g T sep)
    {x : Point E} (hx : Valid g T x) : sep x = none := by
  cases he : sep x with
  | none => rfl
  | some r => exact ((not_lt_of_ge (hx r)) (hs.2 x r he)).elim

omit [Fintype V] [DecidableEq E] in
theorem sep_reject {sep : Point E → Option (Row T E)} (hs : Sep g T sep)
    {x : Point E} (hx : ¬ Valid g T x) : (sep x).isNone = false := by
  cases he : sep x with
  | none => exact (hx (hs.1 x he)).elim
  | some r => rfl

/-- The linear solution space of the explicitly stored active equations. -/
def space (g : Graph V E) (rs : List (Row T E)) : Submodule ℚ (E → ℚ) where
  carrier := {u | ∀ r ∈ rs, linear g r u = 0}
  add_mem' hu hv r hr := by rw [map_add,hu r hr,hv r hr,add_zero]
  zero_mem' r _ := map_zero _
  smul_mem' a _ hu r hr := by rw [map_smul,hu r hr,smul_zero]

noncomputable def free (g : Graph V E) (rs : List (Row T E)) : ℕ :=
  Module.finrank ℚ (space g rs)

omit [Fintype V] [DecidableEq E] in
theorem free_bound (g : Graph V E) (rs : List (Row T E)) :
    free g rs ≤ Fintype.card E := by
  have h := (space g rs).finrank_le
  simpa [free,Module.finrank_pi] using h

omit [Fintype V] [DecidableEq E] in
theorem free_drop {rs : List (Row T E)} {r : Row T E} {v : E → ℤ}
    (hv : ∀ s ∈ rs, eval g (0,v) s = 0) (hn : eval g (0,v) r ≠ 0) :
    free g (r::rs) < free g rs := by
  have hsub : space g (r::rs) ≤ space g rs :=
    fun _ hu s hs => hu s (List.mem_cons_of_mem _ hs)
  by_contra! h
  have he := Submodule.eq_of_le_of_finrank_le hsub h
  have hm : (fun e => (v e : ℚ)) ∈ space g (r::rs) := by
    rw [he]
    intro s hs
    rw [linear_direction,hv s hs,Int.cast_zero]
  have hr := hm r List.mem_cons_self
  rw [linear_direction,Int.cast_eq_zero] at hr
  exact hn hr

/-- After rank exhaustion, the active equations force the point to be
binary. The potentially noncomputable EJ law is used only in this proof. -/
theorem terminal {rs : List (Row T E)} {x : Point E}
    (hx : Valid g T x) (hd : 0 < x.1)
    (ht : ∀ r ∈ rs, eval g x r = 0) (hf : free g rs = 0) :
    let H := univ.filter (fun e => 0 < x.2 e)
    EJ.Covers g T H ∧ normalized x = ind H := by
  have he : space g rs = ⊥ :=
    (Submodule.eq_of_le_of_finrank_le (bot_le : ⊥ ≤ space g rs)
      (by change free g rs ≤ _; rw [hf]; exact Nat.zero_le _)).symm
  obtain ⟨H,hH,h0,h1,hS⟩ := JoinBoxV7.tight_integral_cover (valid_norm hx hd).1
  let z := normalized x
  have hm : ind H - z ∈ space g rs := by
    intro r hr
    rw [linear_sub]
    have ht' : reval g z r = 0 := by
      have hh := eval_normalized (g := g) x hd r
      rw [ht r hr,Int.cast_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (by exact_mod_cast hd.ne')
    rw [ht',sub_zero]
    cases r with
    | lower e => exact h0 e ht'
    | upper e =>
      have hh : z e = 1 := by simp [reval] at ht'; linarith
      simp [reval,h1 e hh]
    | cut S hs =>
      have hh : mass z (g.cut S) = 1 := by simpa [reval,sub_eq_zero] using ht'
      simp [reval,hS S hs hh]
  rw [he,Submodule.mem_bot,sub_eq_zero] at hm
  have hh : (univ.filter fun e => 0 < x.2 e) = H := by
    ext e
    simp only [mem_filter,mem_univ,true_and]
    have ee := congrFun hm e
    have hd' : (0 : ℚ) < (x.1 : ℚ) := by exact_mod_cast hd
    by_cases h : e ∈ H
    · simp [ind,h,z,normalized] at ee
      have hp : (0:ℚ) < (x.2 e : ℚ) / (x.1 : ℚ) := by rw [← ee]; norm_num
      exact iff_of_true (by exact_mod_cast (div_pos_iff_of_pos_right hd').mp hp) h
    · simp [ind,h,z,normalized,hd'.ne'] at ee
      have hz0 : (x.2 e : ℚ) = 0 := by
        exact (div_eq_zero_iff.mp ee.symm).resolve_right hd'.ne' 
      exact iff_of_false (by exact_mod_cast (show ¬ (0 : ℚ) < (x.2 e : ℚ) by rw [hz0]; simp)) h
  rw [hh]
  refine ⟨?_,hm.symm⟩
  have cov := EJ.positive_cover hH
  have hc : univ.filter (fun e => 0 < ind H e) = H := by
    ext e
    rw [mem_filter]
    by_cases h : e ∈ H <;> simp [h,ind]
  simpa [hc] using cov

end PCTSP.ActiveJoin
