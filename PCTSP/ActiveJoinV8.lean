module

public import PCTSP.ActiveJoinStepV8

@[expose] public section

/-! Complete deterministic active-face search and pruning, parameterized
by exact separation and bounded integer-kernel routines. The proof
certifies correctness, exact iteration/query counts, and all visited
homogeneous point sizes. It does not yet implement the two primitives. -/
namespace PCTSP.ActiveJoin
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Graph V E} {T : Finset V}

structure Walk (T : Finset V) (E : Type) where
  point : Point E
  rows : List (Row T E)
  visits : List (Point E)
  calls : ℕ

/-- Entire search; on valid supplied routines and sufficient fuel the
failure branch is unreachable. The list records the visited states. -/
def walk (g : Graph V E) (sep : Point E → Option (Row T E))
    (kernel : List (Row T E) → E → ℤ) (c : E → ℚ) (M f : ℕ) :
    ℕ → List (Row T E) → Point E → Option (Walk T E)
  | 0, rs, x => some ⟨x,rs,[x],0⟩
  | k+1, rs, x =>
    let v := orient c (kernel rs)
    match shoot g sep M f x v with
    | none => none
    | some m =>
      match walk g sep kernel c M f k (m.row::rs) m.y with
      | none => none
      | some a => some ⟨a.point,a.rows,x::a.visits,m.calls+a.calls⟩

structure WalkGood (g : Graph V E) (M f k : ℕ) (c : E → ℚ)
    (rs : List (Row T E)) (x : Point E) (a : Walk T E) : Prop where
  full : free g a.rows = 0
  tight : ∀ r ∈ a.rows, eval g a.point r = 0
  rows_length : a.rows.length = rs.length+k
  visit_length : a.visits.length = k+1
  final_mem : a.point ∈ a.visits
  visits_bound : ∀ y ∈ a.visits, Valid g T y ∧
    0 < y.1 ∧ y.1 ≤ (M : ℤ)^k*x.1
  cost_le : cost c (normalized a.point) ≤ cost c (normalized x)
  calls : a.calls = k*(f+1)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem next_bound {x y : Point E} {M k f : ℕ} (h : y.1 ≤ (M : ℤ)*x.1)
    (hx : 0 ≤ x.1) (hf : M^(k+1+2)*x.1.toNat+1 ≤ 2^f) :
    M^(k+2)*y.1.toNat+1 ≤ 2^f := by
  have he : y.1.toNat ≤ M*x.1.toNat := by
    rw [Int.toNat_le,Int.natCast_mul,Int.toNat_of_nonneg hx]
    exact h
  apply le_trans _ hf
  calc
    M^(k+2)*y.1.toNat+1 ≤ M^(k+2)*(M*x.1.toNat)+1 :=
      Nat.succ_le_succ (Nat.mul_le_mul_left _ he)
    _ = M^(k+1+2)*x.1.toNat+1 := by rw [← mul_assoc,← pow_succ]

omit [Fintype V] [DecidableEq E] in
theorem walk_spec {sep : Point E → Option (Row T E)} {kernel : List (Row T E) → E → ℤ}
    (hs : Sep g T sep) {M f k : ℕ} (hM : 0 < M) (hk : Kernel g T M kernel)
    {c : E → ℚ} {rs : List (Row T E)} {x : Point E}
    (hx : Valid g T x) (hd : 0 < x.1) (ht : ∀ r ∈ rs, eval g x r = 0)
    (hfree : free g rs ≤ k) (hlen : rs.length+k ≤ Fintype.card E)
    (hf : M^(k+2)*x.1.toNat+1 ≤ 2^f) :
    ∃ a, walk g sep kernel c M f k rs x = some a ∧ WalkGood g M f k c rs x a := by
  induction k generalizing x rs with
  | zero =>
    refine ⟨⟨x,rs,[x],0⟩,rfl,⟨Nat.eq_zero_of_le_zero hfree,ht,by simp,by simp,by simp,?_,le_rfl,by simp⟩⟩
    intro y hy
    have hh : y = x := by simpa using hy
    subst y
    exact ⟨hx,hd,by simp⟩
  | succ k ih =>
    let v := orient c (kernel rs)
    have hv : Direction g M rs v := orient_direction c (hk rs (by omega))
    have hh : high M x ≤ 2^f := by
      unfold high
      refine le_trans (Nat.succ_le_succ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hM (by omega : 2 ≤ k+1+2)))) hf
    obtain ⟨m,hm,hm'⟩ := shoot_spec hs hx hd hv (orient_cost c _) hh
    have hnew : ∀ r ∈ m.row::rs, eval g m.y r = 0 := by
      intro r hr
      rcases List.mem_cons.mp hr with h|h
      · subst r
        exact hm'.tight
      · exact hm'.keep r h (ht r h)
    have hdrop := free_drop hv.vanish hm'.independent
    have hbudget := next_bound hm'.cap hd.le hf
    obtain ⟨a,ha,ha'⟩ := ih hm'.valid hm'.pos hnew (by omega) (by simp; omega) hbudget
    let out : Walk T E := ⟨a.point,a.rows,x::a.visits,m.calls+a.calls⟩
    have eq : walk g sep kernel c M f (k+1) rs x = some out := by
      simp only [walk,hm,ha,out,v]
    refine ⟨out,eq,⟨ha'.full,ha'.tight,?_,?_,?_,?_,
      ha'.cost_le.trans hm'.cost_le,?_⟩⟩
    · simp [out,ha'.rows_length]
      omega
    · simp [out,ha'.visit_length]
    · exact List.mem_cons_of_mem _ ha'.final_mem
    · intro y hy
      rcases List.mem_cons.mp hy with h|h
      · subst y
        refine ⟨hx,hd,?_⟩
        have h1 : (1:ℤ) ≤ (M : ℤ)^(k+1) := by
          exact_mod_cast (show 1 ≤ M^(k+1) from Nat.one_le_pow _ _ (by omega))
        simpa using mul_le_mul_of_nonneg_right h1 hd.le
      · obtain ⟨hvalid,hpos,hcap⟩ := ha'.visits_bound y h
        refine ⟨hvalid,hpos,hcap.trans ?_⟩
        calc
          (M : ℤ)^k*m.y.1 ≤ (M : ℤ)^k*((M : ℤ)*x.1) :=
            mul_le_mul_of_nonneg_left hm'.cap (by positivity)
          _ = (M : ℤ)^(k+1)*x.1 := by rw [pow_succ,mul_assoc]
    · simp [out,ha'.calls,hm'.calls_le,Nat.add_mul,Nat.add_comm]

/-- At scale 1, an integral support is feasible exactly when it covers
all odd cuts. Thus the same separator performs pruning as well. -/
def maskPoint (H : Finset E) : Point E := (1,fun e => if e ∈ H then 1 else 0)

def coverTest (sep : Point E → Option (Row T E)) (H : Finset E) : Bool :=
  (sep (maskPoint H)).isNone

omit [Fintype V] in
theorem mask_valid (H : Finset E) : Valid g T (maskPoint H) ↔ EJ.Covers g T H := by
  have eq (S : Finset V) : (∑ e ∈ g.cut S, (maskPoint H).2 e) = ((H ∩ g.cut S).card : ℤ) := by
    simp [maskPoint,sum_boole,inter_comm]
  constructor
  · intro h S hs
    have he := h (.cut S hs)
    change 0 ≤ (∑ e ∈ g.cut S, (maskPoint H).2 e) - 1 at he
    rw [eq] at he
    exact card_pos.mp (by omega)
  · intro h r
    cases r with
    | lower e => simp [eval,maskPoint]; split <;> norm_num
    | upper e => simp [eval,maskPoint]; split <;> norm_num
    | cut S hs =>
      have he := card_pos.mpr (h S hs)
      change 0 ≤ (∑ e ∈ g.cut S, (maskPoint H).2 e) - 1
      rw [eq]
      omega

omit [Fintype V] in
theorem cover_exact {sep : Point E → Option (Row T E)} (hs : Sep g T sep) :
    JoinPrune.Exact g T (coverTest sep) := by
  intro H
  rw [← mask_valid]
  constructor
  · intro h
    exact hs.1 _ (Option.isNone_iff_eq_none.mp h)
  · intro h
    unfold coverTest
    rw [sep_accept hs h]
    rfl

structure Solution (T : Finset V) (E : Type) where
  join : Finset E
  history : Walk T E
  pruneCalls : ℕ

def solve (g : Graph V E) (sep : Point E → Option (Row T E))
    (kernel : List (Row T E) → E → ℤ) (c : E → ℚ) (M f : ℕ)
    (order : List E) (x : Point E) : Option (Solution T E) :=
  match walk g sep kernel c M f (Fintype.card E) [] x with
  | none => none
  | some a =>
    let H := univ.filter (fun e => 0 < a.point.2 e)
    let pr := JoinPrune.scan (coverTest sep) order H
    some ⟨pr.1,a,pr.2⟩

/-- Uniform deterministic algorithm in the two-primitive model. Number
of iterations = |E| and separator calls ≤ |E|·(f+2). -/
theorem solve_spec {sep : Point E → Option (Row T E)} {kernel : List (Row T E) → E → ℤ}
    (hs : Sep g T sep) {M f : ℕ} (hM : 0 < M) (hk : Kernel g T M kernel)
    {c : E → ℚ} (hc : ∀ e, 0 ≤ c e) {x : Point E}
    (hx : Valid g T x) (hd : 0 < x.1) (order : List E) (hn : order.Nodup)
    (he : ∀ e, e ∈ order) (hf : M^(Fintype.card E+2)*x.1.toNat+1 ≤ 2^f) :
    ∃ a, solve g sep kernel c M f order x = some a ∧
      WalkGood g M f (Fintype.card E) c [] x a.history ∧
      Join g T a.join ∧ cost c (ind a.join) ≤ cost c (normalized x) ∧
      a.history.calls + a.pruneCalls ≤ Fintype.card E*(f+2) := by
  obtain ⟨a,ha,ha'⟩ := walk_spec hs hM hk hx hd (rs := [])
    (by simp) (free_bound g []) (by simp) hf
  obtain ⟨hvalid,hpos,_⟩ := ha'.visits_bound _ ha'.final_mem
  obtain ⟨hcov,hbin⟩ := terminal hvalid hpos ha'.tight ha'.full
  let H := univ.filter (fun e => 0 < a.point.2 e)
  let pr := JoinPrune.scan (coverTest sep) order H
  obtain ⟨_,hj,hcost,hcnt⟩ := JoinPrune.scan_join (cover_exact hs) order hn he H hcov c hc
  refine ⟨⟨pr.1,a,pr.2⟩,by simp [solve,ha,pr,H],ha',hj,?_,?_⟩
  · exact hcost.trans (hbin ▸ ha'.cost_le)
  · change a.calls + pr.2 ≤ Fintype.card E*(f+2)
    rw [ha'.calls]
    have hcnt' : pr.2 ≤ Fintype.card E := hcnt
    rw [show f+2 = f+1+1 by omega,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_left hcnt' _

end PCTSP.ActiveJoin

#print axioms PCTSP.ActiveJoin.solve_spec
