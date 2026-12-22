module

public import PCTSP.ActiveJoinCoreV8

@[expose] public section

/-! Executable exact forward ray shooting. For a cost-domination witness
(one integral cover, not a decomposition) a zero-length step is allowed:
it adds an independent active row without changing the normalized point.
This avoids two preliminary tiny probes. Binary search is adapted from
WTAP Uniform/Frontier/RealDecompQuery.lean. -/
namespace PCTSP.ActiveJoin
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Graph V E} {T : Finset V}

def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, l, _ => (l,0)
  | f+1, l, h =>
    let m := (l+h)/2
    let r := if test m then bisect test f m h else bisect test f l m
    (r.1,r.2+1)

theorem bisect_spec (test : ℕ → Bool) (f l h : ℕ)
    (hl : test l = true) (hh : test h = false) (hle : l < h) (hd : h ≤ l + 2^f) :
    let a := bisect test f l h
    l ≤ a.1 ∧ a.1 < h ∧ test a.1 = true ∧ test (a.1+1) = false ∧ a.2 = f := by
  induction f generalizing l h with
  | zero =>
    simp only [pow_zero] at hd
    have e : l+1 = h := by omega
    simp [bisect,hl,hh,e,hle]
  | succ f ih =>
    rw [pow_succ] at hd
    let m := (l+h)/2
    change l ≤ _ ∧ _
    simp only [bisect]
    cases he : test m with
    | true =>
      simp only [show (l+h)/2 = m from rfl, he, if_true]
      have hmh : m < h := by unfold m; omega
      obtain ⟨a,b,c,d,e⟩ := ih m h he hh hmh (by unfold m; omega)
      exact ⟨le_trans (by unfold m; omega) a,b,c,d,congrArg (· + 1) e⟩
    | false =>
      simp only [show (l+h)/2 = m from rfl, he, Bool.false_eq_true, if_false]
      have hlm : l < m := by
        by_contra hn
        have hem : m = l := by unfold m at *; omega
        rw [hem,hl] at he
        contradiction
      obtain ⟨a,b,c,d,e⟩ := ih l m hl he hlm (by unfold m; omega)
      exact ⟨a,lt_trans b (by unfold m; omega),c,d,congrArg (· + 1) e⟩

/-- Kernel output on an underdetermined matrix of active rows. The
uniform directional-loss bound concerns ALL rows, not just stored rows. -/
structure Direction (g : Graph V E) (M : ℕ) (rs : List (Row T E))
    (v : E → ℤ) : Prop where
  nonzero : ∃ e, v e ≠ 0
  vanish : ∀ r ∈ rs, eval g (0,v) r = 0
  bound : ∀ r : Row T E, -(M : ℤ) ≤ eval g (0,v) r ∧ eval g (0,v) r ≤ M

def Kernel (g : Graph V E) (T : Finset V) (M : ℕ)
    (kernel : List (Row T E) → E → ℤ) : Prop :=
  ∀ rs, rs.length < Fintype.card E → Direction g M rs (kernel rs)

def orient (c : E → ℚ) (v : E → ℤ) : E → ℤ :=
  if cost c (fun e => (v e : ℚ)) < 0 then fun e => -v e else v

omit [Fintype V] [DecidableEq E] in
theorem eval_neg_direction (v : E → ℤ) (r : Row T E) :
    eval g (0,fun e => -v e) r = -eval g (0,v) r := by
  cases r <;> simp [eval,sum_neg_distrib]

omit [Fintype V] [DecidableEq E] in
theorem orient_direction {M : ℕ} {rs : List (Row T E)} {v : E → ℤ}
    (c : E → ℚ) (hv : Direction g M rs v) : Direction g M rs (orient c v) := by
  unfold orient
  split
  · obtain ⟨e,he⟩ := hv.nonzero
    refine ⟨⟨e,by simp [he]⟩,?_,?_⟩
    · intro r hr
      rw [eval_neg_direction,hv.vanish r hr,neg_zero]
    · intro r
      rw [eval_neg_direction]
      have h := hv.bound r
      omega
  · exact hv

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem orient_cost (c : E → ℚ) (v : E → ℤ) :
    0 ≤ cost c (fun e => (orient c v e : ℚ)) := by
  unfold orient
  split
  · next h =>
    simp only [Int.cast_neg,cost,mul_neg,sum_neg_distrib] at *
    linarith
  · next h => exact le_of_not_gt h

def high (M : ℕ) (x : Point E) : ℕ := M^2 * x.1.toNat+1

def probe (M k : ℕ) (x : Point E) (v : E → ℤ) : Point E :=
  next x (0,v) ((M : ℤ)^2) k

def test (sep : Point E → Option (Row T E)) (M : ℕ) (x : Point E) (v : E → ℤ)
    (k : ℕ) : Bool := (sep (probe M k x v)).isNone

omit [Fintype V] [DecidableEq E] in
theorem test_zero {sep : Point E → Option (Row T E)} (hs : Sep g T sep)
    {M : ℕ} {x : Point E} {v : E → ℤ} (hx : Valid g T x) :
    test sep M x v 0 = true := by
  unfold test
  rw [sep_accept hs]
  · rfl
  · intro r
    rw [probe,eval_next,Nat.cast_zero,zero_mul,sub_zero]
    exact mul_nonneg (sq_nonneg _) (hx r)

omit [Fintype V] [DecidableEq E] in
theorem test_high {sep : Point E → Option (Row T E)} (hs : Sep g T sep)
    {M : ℕ} {x : Point E} {v : E → ℤ} {rs : List (Row T E)}
    (hx : Valid g T x) (hd : 0 < x.1) (hv : Direction g M rs v) :
    test sep M x v (high M x) = false := by
  unfold test
  apply sep_reject hs
  intro hbad
  obtain ⟨e,he⟩ := hv.nonzero
  have hh := valid_box hbad e
  have hh0 := valid_box hx e
  have heq : (high M x : ℤ) = ((M : ℤ)^2)*x.1+1 := by
    simp [high,Int.toNat_of_nonneg hd.le]
  simp only [probe,next,mul_zero,sub_zero,heq] at hh
  have hnon : 0 ≤ (M : ℤ)^2*x.1 := mul_nonneg (sq_nonneg _) hd.le
  rcases lt_or_gt_of_ne he with hneg|hpos
  · have hsmall : v e ≤ -1 := by omega
    have hh' := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (M : ℤ)^2*x.1+1 by omega)
    rw [mul_neg_one] at hh'
    have hxx := mul_nonneg (sq_nonneg (M : ℤ)) hh0.1
    omega
  · have hlarge : (1:ℤ) ≤ v e := by omega
    have hh' := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ (M : ℤ)^2*x.1+1 by omega)
    rw [mul_one] at hh'
    have hxx := mul_le_mul_of_nonneg_left hh0.2 (sq_nonneg (M : ℤ))
    omega

structure Move (T : Finset V) (E : Type) where
  y : Point E
  row : Row T E
  calls : ℕ

/-- Only one exact forward ray search. A zero-length step is permitted. -/
def shoot (g : Graph V E) (sep : Point E → Option (Row T E))
    (M f : ℕ) (x : Point E) (v : E → ℤ) : Option (Move T E) :=
  let q := bisect (test sep M x v) f 0 (high M x)
  match sep (probe M (q.1+1) x v) with
  | none => none
  | some r =>
    some ⟨next x (0,v) (eval g (0,v) r) (eval g x r),r,q.2+1⟩

structure Advance (g : Graph V E) (M f : ℕ) (c : E → ℚ) (rs : List (Row T E))
    (x : Point E) (v : E → ℤ) (m : Move T E) : Prop where
  valid : Valid g T m.y
  pos : 0 < m.y.1
  cap : m.y.1 ≤ (M : ℤ)*x.1
  keep : ∀ r ∈ rs, eval g x r = 0 → eval g m.y r = 0
  tight : eval g m.y m.row = 0
  independent : eval g (0,v) m.row ≠ 0
  cost_le : cost c (normalized m.y) ≤ cost c (normalized x)
  calls_le : m.calls = f+1

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem cost_move {c : E → ℚ} {x : Point E} {v : E → ℤ} {a b : ℤ}
    (hd : 0 < x.1) (ha : 0 ≤ a) (hb : 0 < b)
    (hc : 0 ≤ cost c (fun e => (v e : ℚ))) :
    cost c (normalized (next x (0,v) b a)) ≤ cost c (normalized x) := by
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hd' : (0 : ℚ) < (x.1 : ℚ) := by exact_mod_cast hd
  let t : ℚ := (a : ℚ) / ((b : ℚ) * (x.1 : ℚ))
  have ht : 0 ≤ t := div_nonneg (by exact_mod_cast ha) (mul_nonneg hb'.le hd'.le)
  have he (e : E) : normalized (next x (0,v) b a) e =
      normalized x e - t * (v e : ℚ) := by
    simp only [normalized,next,mul_zero,sub_zero,Int.cast_sub,Int.cast_mul,t]
    field_simp
  have he' : cost c (normalized (next x (0,v) b a)) =
      cost c (normalized x) - t * cost c (fun e => (v e : ℚ)) := by
    simp only [cost,he,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro e _
    ring
  rw [he']
  exact sub_le_self _ (mul_nonneg ht hc)

omit [Fintype V] [DecidableEq E] in
theorem shoot_spec {sep : Point E → Option (Row T E)} (hs : Sep g T sep)
    {M f : ℕ} {x : Point E} {v : E → ℤ} {rs : List (Row T E)} {c : E → ℚ}
    (hx : Valid g T x) (hd : 0 < x.1) (hv : Direction g M rs v)
    (hc : 0 ≤ cost c (fun e => (v e : ℚ))) (hf : high M x ≤ 2^f) :
    ∃ m, shoot g sep M f x v = some m ∧ Advance g M f c rs x v m := by
  let q := bisect (test sep M x v) f 0 (high M x)
  have hq := bisect_spec (test sep M x v) f 0 (high M x)
    (test_zero hs hx) (test_high hs hx hd hv) (by simp [high]) (by simpa using hf)
  change 0 ≤ q.1 ∧ q.1 < high M x ∧ test sep M x v q.1 = true ∧
    test sep M x v (q.1+1) = false ∧ q.2 = f at hq
  have hlo : Valid g T (probe M q.1 x v) :=
    hs.1 _ (Option.isNone_iff_eq_none.mp hq.2.2.1)
  have hhi := hq.2.2.2.1
  let k := q.1
  cases hr : sep (probe M (k+1) x v) with
  | none =>
    simp [test,k,hr] at hhi
  | some r =>
    let a := eval g x r
    let b := eval g (0,v) r
    let m : Move T E := ⟨next x (0,v) b a,r,q.2+1⟩
    have heq : shoot g sep M f x v = some m := by simp [shoot,q,k,hr,m,a,b]
    have hbad := hs.2 _ _ hr
    rw [probe,eval_next,Nat.cast_add,Nat.cast_one] at hbad
    change ((M : ℤ)^2)*a - ((k : ℤ)+1)*b < 0 at hbad
    have ha : 0 ≤ a := hx r
    have hb : 0 < b := by
      by_contra! h
      exact (not_lt_of_ge (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ (k : ℤ)+1) h).trans (mul_nonneg (sq_nonneg _) ha)))) hbad
    have hbM : b ≤ M := (hv.bound r).2
    have hlos (s : Row T E) :
        0 ≤ ((M : ℤ)^2)*eval g x s - (k : ℤ)*eval g (0,v) s := by
      have hh := hlo s
      rwa [probe,eval_next] at hh
    have hvalid : Valid g T m.y := by
      intro s
      change 0 ≤ eval g (next x (0,v) b a) s
      rw [eval_next]
      exact JoinRayV7.all_rows_after_snap (eval g x) (eval g (0,v))
        a b k M ha hb hbM hx (fun s => (hv.bound s).2) hlos hbad s
    refine ⟨m,heq,⟨hvalid,?_,?_,?_,?_,hb.ne',?_,?_⟩⟩
    · change 0 < b*x.1-a*0
      rw [mul_zero,sub_zero]
      exact mul_pos hb hd
    · change b*x.1-a*0 ≤ (M : ℤ)*x.1
      rw [mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_right hbM hd.le
    · intro s hs ht
      change eval g (next x (0,v) b a) s = 0
      rw [eval_next,ht,hv.vanish s hs,mul_zero,mul_zero,sub_zero]
    · change eval g (next x (0,v) b a) r = 0
      rw [eval_next]
      exact JoinRayV7.blocking_row_tight _ _
    · exact cost_move hd ha hb hc
    · exact congrArg (·+1) hq.2.2.2.2

end PCTSP.ActiveJoin
