module

public import PCTSP.RuntimeGrowthV8

@[expose] public section

/-! Concrete counted list evaluations for the sparse resource queries.
Work charges a fixed number of primitive row inspections and rational
operations, rather than a bound on the Lean evaluator itself. -/
namespace PCTSP.ExecutableGrowthV8.Counted
open Finset Growth Growth.Next

structure Work (A : Type) where
  val : A
  steps : ℕ

def sumRows {A : Type} (f : A → Work ℚ) : List A → Work ℚ
  | [] => ⟨0,0⟩
  | a :: tail =>
    let x := f a
    let y := sumRows f tail
    ⟨x.val+y.val,x.steps+y.steps+1⟩

theorem sumRows_val {A : Type} (f : A → Work ℚ) (ls : List A) :
    (sumRows f ls).val = (ls.map (fun a => (f a).val)).sum := by
  induction ls with
  | nil => rfl
  | cons a tail ih => simp [sumRows,ih]

theorem sumRows_steps {A : Type} (f : A → Work ℚ) (ls : List A) :
    (sumRows f ls).steps = (ls.map (fun a => (f a).steps)).sum + ls.length := by
  induction ls with
  | nil => rfl
  | cons a tail ih => simp [sumRows,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem sumRows_bound {A : Type} (f : A → Work ℚ) (ls : List A) (N : ℕ)
    (h : ∀ a ∈ ls, (f a).steps ≤ N) : (sumRows f ls).steps ≤ ls.length*(N+1) := by
  induction ls with
  | nil => simp [sumRows]
  | cons a tail ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [sumRows,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def findRows {A : Type} (test : A → Work Bool) : List A → Work (Option A)
  | [] => ⟨none,0⟩
  | a :: tail =>
    let p := test a
    if p.val then ⟨some a,p.steps+1⟩
    else let rest := findRows test tail
         ⟨rest.val,p.steps+1+rest.steps⟩

theorem findRows_val {A : Type} (test : A → Work Bool) (ls : List A) :
    (findRows test ls).val = ls.find? (fun a => (test a).val) := by
  induction ls with
  | nil => rfl
  | cons a tail ih => by_cases h : (test a).val <;> simp [findRows,h,ih]

theorem findRows_bound {A : Type} (test : A → Work Bool) (ls : List A) (N : ℕ)
    (h : ∀ a ∈ ls, (test a).steps ≤ N) : (findRows test ls).steps ≤ ls.length*(N+1) := by
  induction ls with
  | nil => simp [findRows]
  | cons a tail ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hz : (test a).val <;> simp [findRows,hz,Nat.add_mul] <;> omega

/-- A table lookup scans a materialized list of key-value rows. -/
def lookup {A : Type} [DecidableEq A] (rows : List (A × ℚ)) (key : A) : Work ℚ :=
  sumRows (fun (row : A × ℚ) => ⟨if row.1 = key then row.2 else 0,1⟩) rows

theorem lookup_bound {A : Type} [DecidableEq A] (rows : List (A × ℚ)) (key : A) :
    (lookup rows key).steps ≤ 2*rows.length := by
  simpa [lookup,Nat.mul_comm] using sumRows_bound
    (fun (row : A × ℚ) => ⟨if row.1 = key then row.2 else 0,1⟩) rows 1 (by simp)

theorem lookup_spec {A : Type} [DecidableEq A] (keys : List A) (hn : keys.Nodup) (f : A → ℚ) (key : A) :
    (lookup (keys.map (fun a => (a,f a))) key).val = if key ∈ keys then f key else 0 := by
  rw [lookup,sumRows_val,List.map_map]
  change (keys.map (fun a => if a = key then f a else 0)).sum = _
  rw [← List.sum_toFinset _ hn]
  simp

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}

/-- Materialized current profile. No coordinate outside the finite
historical regions is stored. -/
structure PackedProfile (V : Type) where
  regions : List (Finset V)
  parts : List (Finset V)
  vertices : List V
  elapsed : List (Finset V × ℚ)
  grow : List (Finset V × ℚ)
  pay : List ((Finset V × V) × ℚ)

def pack (s : Run g Q flag c β) (rs ps : List (Finset V)) (vs : List V) : PackedProfile V :=
  ⟨rs,ps,vs,rs.map (fun C => (C,s.p.elapsed C)),rs.map (fun C => (C,s.p.grow C)),
    (rs.product vs).map (fun p => (p,s.p.pay p.1 p.2))⟩

structure PackedOK (s : Run g Q flag c β) (a : PackedProfile V) : Prop where
  reg : a.regions.toFinset = s.f.fam
  regN : a.regions.Nodup
  part : a.parts.toFinset = s.f.P
  partN : a.parts.Nodup
  v : a.vertices.toFinset = univ
  vN : a.vertices.Nodup
  time : a.elapsed = a.regions.map (fun C => (C,s.p.elapsed C))
  act : a.grow = a.regions.map (fun C => (C,s.p.grow C))
  payment : a.pay = (a.regions.product a.vertices).map (fun p => (p,s.p.pay p.1 p.2))

/-- The actual ordered state produces such a packed profile. -/
def packState (u : State g Q flag c β) (vs : List V) (hv : ∀ v, v ∈ vs) : PackedProfile V :=
  pack u.run (u.forest.regionList vs hv) (u.forest.parts vs) vs

theorem packState_ok (u : State g Q flag c β) (vs : List V) (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) :
    PackedOK u.run (packState u vs hv) := by
  refine ⟨?_,u.forest.regionList_nodup vs hv,?_,u.forest.parts_nodup vs,?_,hn,rfl,rfl,rfl⟩
  · change (u.forest.regionList vs hv).toFinset = u.run.f.fam
    ext C; simp [u.forest.regionList_mem vs hv,u.same]
  · change (u.forest.parts vs).toFinset = u.run.f.P
    ext C; simp [u.forest.parts_mem vs hv,u.same]
  · ext v; simp [packState,pack,hv]

variable {s : Run g Q flag c β} {a : PackedProfile V}
namespace PackedOK
variable (h : PackedOK s a)
include h

theorem reg_length : a.regions.length ≤ 2*Fintype.card V := by
  rw [← List.toFinset_card_of_nodup h.regN,h.reg]
  exact s.f.sizes.1.trans' (Nat.le_add_right _ _)

theorem part_length : a.parts.length ≤ Fintype.card V := by
  rw [← List.toFinset_card_of_nodup h.partN,h.part]
  exact s.f.count

theorem v_length : a.vertices.length = Fintype.card V := by
  rw [← List.toFinset_card_of_nodup h.vN,h.v,card_univ]

theorem time_val (C : Finset V) : (lookup a.elapsed C).val = s.p.elapsed C := by
  rw [h.time,lookup_spec _ h.regN]
  by_cases hc : C ∈ a.regions
  · simp [hc]
  · simp [hc,s.support C (by rwa [← h.reg,List.mem_toFinset])]

theorem act_val (C : Finset V) : (lookup a.grow C).val = s.p.grow C := by
  rw [h.act,lookup_spec _ h.regN]
  by_cases hc : C ∈ a.regions
  · simp [hc]
  · simp [hc,s.p.no_time C (s.support C (by rwa [← h.reg,List.mem_toFinset]))]

theorem pay_val (C : Finset V) (v : V) : (lookup a.pay (C,v)).val = s.p.pay C v := by
  rw [h.payment]
  change (lookup ((a.regions ×ˢ a.vertices).map (fun p => (p,s.p.pay p.1 p.2))) (C,v)).val = _
  rw [lookup_spec _ (h.regN.product h.vN)]
  have hv : v ∈ a.vertices := by rw [← List.mem_toFinset,h.v]; simp
  by_cases hc : C ∈ a.regions
  · simp [hc,hv]
  · simp [hc,s.p.no_pay C (s.p.no_time C (s.support C (by rwa [← h.reg,List.mem_toFinset])))]

theorem time_cost (C : Finset V) : (lookup a.elapsed C).steps ≤ 4*Fintype.card V := by
  refine (lookup_bound _ _).trans ?_
  rw [h.time,List.length_map]
  have hr := h.reg_length
  omega

theorem act_cost (C : Finset V) : (lookup a.grow C).steps ≤ 4*Fintype.card V := by
  refine (lookup_bound _ _).trans ?_
  rw [h.act,List.length_map]
  have hr := h.reg_length
  omega

theorem pay_cost (C : Finset V) (v : V) : (lookup a.pay (C,v)).steps ≤ 4*Fintype.card V*Fintype.card V := by
  refine (lookup_bound _ _).trans ?_
  rw [h.payment,List.length_map]
  change 2 * (a.regions ×ˢ a.vertices).length ≤ _
  rw [List.length_product,h.v_length,← mul_assoc]
  have hr := h.reg_length
  exact Nat.mul_le_mul_right _ (by omega)
end PackedOK

/-- Resource use and payer choice directly over the materialized list,
charging each lookup and each inspected component/vertex. -/
def spent (a : PackedProfile V) (v : V) : Work ℚ :=
  sumRows (fun C => lookup a.pay (C,v)) a.regions

def load (g : Graph V E) (a : PackedProfile V) (e : E) : Work ℚ :=
  sumRows (fun C => if crosses g C e then let x := lookup a.grow C; ⟨x.val,x.steps+1⟩ else ⟨0,1⟩) a.regions

def payer (a : PackedProfile V) (β : V → ℚ) (C : Finset V) : Work (Option V) :=
  findRows (fun v => let x := spent a v; ⟨decide (v ∈ C ∧ x.val < β v),x.steps+2⟩) a.vertices

/-- Conservative primitive row-operation ceilings. All are polynomials
in n, and include linear-size key-membership inspections. -/
def spentCap (n : ℕ) := 2*n*(4*n*n+1)
def loadCap (n : ℕ) := 2*n*(4*n+2)
def payerCap (n : ℕ) := n*(spentCap n+3)
def rateCap (n : ℕ) := payerCap n + n + 4

def rateGrow (a : PackedProfile V) (β : V → ℚ) (Q : Finset V) (flag : Bool) (C : Finset V) : Work ℚ :=
  if C ∈ a.parts then
    if Disjoint C Q then let p := payer a β C; ⟨if p.val.isSome then 1 else 0,p.steps+a.parts.length+4⟩
    else ⟨if flag then 1 else 0,a.parts.length+4⟩
  else ⟨0,a.parts.length+1⟩

def ratePay (a : PackedProfile V) (β : V → ℚ) (Q : Finset V) (C : Finset V) (v : V) : Work ℚ :=
  if C ∈ a.parts ∧ Disjoint C Q then
    let p := payer a β C
    ⟨if p.val = some v then 1 else 0,p.steps+a.parts.length+4⟩
  else ⟨0,a.parts.length+2⟩

def rateTime (a : PackedProfile V) (C : Finset V) : Work ℚ :=
  ⟨if C ∈ a.parts then 1 else 0,a.parts.length+1⟩

namespace PackedOK
variable (h : PackedOK s a)
include h

theorem spent_val (v : V) : (spent a v).val = s.p.spent v := by
  rw [spent,sumRows_val,← List.sum_toFinset _ h.regN,h.reg,← s.spent_fam]
  exact sum_congr rfl fun C _ => h.pay_val C v

theorem load_val (e : E) : (load g a e).val = s.p.load g e := by
  rw [load,sumRows_val,← List.sum_toFinset _ h.regN,h.reg,← s.load_fam]
  refine sum_congr rfl fun C _ => ?_
  by_cases hc : e ∈ g.cut C
  · simp [crosses_eq, hc, h.act_val]
  · simp [crosses_eq, hc]

theorem payer_val (C : Finset V) : (payer a β C).val = Growth.payer s a.vertices C := by
  unfold payer Growth.payer
  rw [findRows_val]
  congr 1
  funext v
  simp [eligible,h.spent_val]

theorem spent_cost (v : V) : (spent a v).steps ≤ spentCap (Fintype.card V) := by
  exact (sumRows_bound _ _ _ (fun C _ => h.pay_cost C v)).trans (Nat.mul_le_mul_right _ h.reg_length)

theorem load_cost (e : E) : (load g a e).steps ≤ loadCap (Fintype.card V) := by
  refine (sumRows_bound _ _ (4*Fintype.card V+1) (fun C _ => ?_)).trans (Nat.mul_le_mul_right _ h.reg_length)
  split
  · exact Nat.add_le_add_right (h.act_cost C) 1
  · change 1 ≤ _
    omega

theorem payer_cost (C : Finset V) : (payer a β C).steps ≤ payerCap (Fintype.card V) := by
  refine (findRows_bound _ _ (spentCap (Fintype.card V)+2) (fun v _ => ?_)).trans ?_
  · exact Nat.add_le_add_right (h.spent_cost v) 2
  · rw [h.v_length]; rfl

theorem part_mem (C : Finset V) : C ∈ a.parts ↔ C ∈ s.f.P := by rw [← h.part,List.mem_toFinset]

theorem rateGrow_cost (C : Finset V) : (rateGrow a β Q flag C).steps ≤ rateCap (Fintype.card V) := by
  unfold rateGrow rateCap
  have hh := h.part_length
  have hp := h.payer_cost C
  split
  · split <;> simp only <;> omega
  · simp only; omega

theorem ratePay_cost (C : Finset V) (v : V) : (ratePay a β Q C v).steps ≤ rateCap (Fintype.card V) := by
  unfold ratePay rateCap
  have hh := h.part_length
  have hp := h.payer_cost C
  split <;> simp only <;> omega

theorem rateTime_cost (C : Finset V) : (rateTime a C).steps ≤ rateCap (Fintype.card V) := by
  unfold rateTime rateCap
  have hh := h.part_length
  simp only; omega

variable (hv : ∀ v, v ∈ a.vertices)

theorem ratePay_val (C : Finset V) (v : V) : (ratePay a β Q C v).val =
    (orderedRates s a.vertices hv).val.q.pay C v := by
  rw [(orderedRates s a.vertices hv).property]
  simp only [ratePay,orderedPay,h.part_mem,h.payer_val]
  split <;> rfl

theorem rateTime_val (C : Finset V) : (rateTime a C).val =
    (orderedRates s a.vertices hv).val.q.elapsed C := by
  unfold orderedRates rateTime
  simp [h.part_mem]

theorem rateGrow_val (C : Finset V) : (rateGrow a β Q flag C).val =
    (orderedRates s a.vertices hv).val.q.grow C := by
  let d := (orderedRates s a.vertices hv).val
  change (rateGrow a β Q flag C).val = d.q.grow C
  by_cases hc : C ∈ a.parts
  · have hc' := (h.part_mem C).mp hc
    by_cases hd : Disjoint C Q
    · have hp := d.q.paid C
      rw [if_pos hd] at hp
      have he (v : V) : d.q.pay C v = orderedPay s a.vertices C v := (orderedRates s a.vertices hv).property C v
      simp_rw [he] at hp
      rw [← hp]
      cases hs : Growth.payer s a.vertices C with
      | none => simp [rateGrow,hc,hd,h.payer_val,hs,orderedPay,hc']
      | some v => simp [rateGrow,hc,hd,h.payer_val,hs,orderedPay,hc',eq_comm]
    · by_cases hf : flag = false
      · rw [d.q.inactive hf C hd]
        simp [rateGrow,hc,hd,hf]
      · have ht : flag = true := by cases flag <;> simp_all
        have hh := d.base ht C hc' hd
        have he := (d.binaryGrow C).resolve_left hh.ne'
        rw [he]
        simp [rateGrow,hc,hd,ht]
  · have hc' := mt (h.part_mem C).mpr hc
    simp [rateGrow,hc,d.q.no_time C (d.support C hc')]

end PackedOK
def separated (g : Graph V E) (a : PackedProfile V) (e : E) : Work Bool :=
  let q := findRows (fun C => ⟨crosses g C e,1⟩) a.parts
  ⟨q.val.isSome,q.steps+1⟩

def edgeRate (g : Graph V E) (a : PackedProfile V) (β : V → ℚ) (Q : Finset V) (flag : Bool) (e : E) : Work ℚ :=
  sumRows (fun C => if crosses g C e then let x := rateGrow a β Q flag C; ⟨x.val,x.steps+1⟩ else ⟨0,1⟩) a.parts

def payRate (a : PackedProfile V) (β : V → ℚ) (Q : Finset V) (v : V) : Work ℚ :=
  sumRows (fun C => ratePay a β Q C v) a.parts

def tableCap (n : ℕ) := n*(rateCap n+2)
def candidateCap (n : ℕ) := 2*n+1 + loadCap n + spentCap n + tableCap n + 4

/-- One complete event candidate, sharing its computed load/spent value
between the tests. -/
def candidateWork (g : Graph V E) (a : PackedProfile V) (c : E → ℚ) (β : V → ℚ) (Q : Finset V) (flag : Bool) :
    E ⊕ V → Work (Option ℚ)
  | .inl e =>
    let sep := separated g a e
    let l := load g a e
    if sep.val = true ∧ l.val = c e then ⟨some 0,sep.steps+l.steps+2⟩
    else
      let r := edgeRate g a β Q flag e
      ⟨if 0 < r.val then some ((c e-l.val)/r.val) else none,sep.steps+l.steps+r.steps+4⟩
  | .inr v =>
    let l := spent a v
    let r := payRate a β Q v
    ⟨if 0 < r.val then some ((β v-l.val)/r.val) else none,l.steps+r.steps+3⟩

namespace PackedOK
variable (h : PackedOK s a)
include h

theorem separated_val (e : E) : (separated g a e).val = (sparseTable (orderedRates s a.vertices
    (fun v => by rw [← List.mem_toFinset,h.v]; simp)).val).separated e := by
  have he : (separated g a e).val = true ↔ ∃ C ∈ s.f.P, e ∈ g.cut C := by
    simp [separated,findRows_val,List.find?_isSome,crosses_spec,h.part_mem]
  have hf := (sparse_current (orderedRates s a.vertices
    (fun v => by rw [← List.mem_toFinset,h.v]; simp)).val).sep e
  exact Bool.eq_iff_iff.mpr (he.trans hf.symm)

theorem separated_cost (e : E) : (separated g a e).steps ≤ 2*Fintype.card V+1 := by
  unfold separated
  have hh := findRows_bound (fun C => ⟨crosses g C e,1⟩) a.parts 1 (by simp)
  have hp := h.part_length
  simp only at *
  omega

theorem edgeRate_cost (e : E) : (edgeRate g a β Q flag e).steps ≤ tableCap (Fintype.card V) := by
  refine (sumRows_bound _ _ (rateCap (Fintype.card V)+1) (fun C _ => ?_)).trans (Nat.mul_le_mul_right _ h.part_length)
  split
  · exact Nat.add_le_add_right (h.rateGrow_cost C) 1
  · change 1 ≤ _; omega

theorem payRate_cost (v : V) : (payRate a β Q v).steps ≤ tableCap (Fintype.card V) :=
  (sumRows_bound _ _ _ (fun C _ => h.ratePay_cost C v)).trans <|
    (Nat.mul_le_mul_right _ h.part_length).trans (Nat.mul_le_mul_left _ (by omega))

variable (hv : ∀ v, v ∈ a.vertices)

theorem edgeRate_val (e : E) : (edgeRate g a β Q flag e).val =
    (sparseTable (orderedRates s a.vertices hv).val).edgeRate e := by
  rw [edgeRate,sumRows_val,← List.sum_toFinset _ h.partN,h.part]
  refine sum_congr rfl fun C _ => ?_
  by_cases hc : crosses g C e = true <;> simp [hc,h.rateGrow_val hv]

theorem payRate_val (v : V) : (payRate a β Q v).val =
    (sparseTable (orderedRates s a.vertices hv).val).payRate v := by
  rw [payRate,sumRows_val,← List.sum_toFinset _ h.partN,h.part]
  exact sum_congr rfl fun C _ => h.ratePay_val hv C v

theorem candidate_val (row : E ⊕ V) : (candidateWork g a c β Q flag row).val =
    candidate c β (sparseTable (orderedRates s a.vertices hv).val) row := by
  have cur := sparse_current (orderedRates s a.vertices hv).val
  cases row with
  | inl e =>
    simp only [candidateWork,candidate,h.separated_val e,h.load_val,h.edgeRate_val hv]
    rw [cur.load e]
    split <;> rfl
  | inr v =>
    simp only [candidateWork,candidate,h.spent_val,h.payRate_val hv,cur.spent]

theorem candidate_cost (row : E ⊕ V) : (candidateWork g a c β Q flag row).steps ≤ candidateCap (Fintype.card V) := by
  unfold candidateCap
  cases row with
  | inl e =>
    have h1 := h.separated_cost e
    have h2 := h.load_cost e
    have h3 := h.edgeRate_cost e
    by_cases hz : (separated g a e).val = true ∧ (load g a e).val = c e
    · simp [candidateWork,hz]
      omega
    · simp [candidateWork,hz]
      omega
  | inr v =>
    have h1 := h.spent_cost v
    have h2 := h.payRate_cost v
    simp only [candidateWork]
    omega
end PackedOK

/-- Left-biased minimum with its actual counted candidate evaluations. -/
def selectRows {A : Type} (f : A → Work (Option ℚ)) : List A → Work (Option (A × ℚ))
  | [] => ⟨none,0⟩
  | a :: tail =>
    let x := f a
    let z := selectRows f tail
    let best := match x.val,z.val with
      | none,k => k
      | some t,none => some (a,t)
      | some t,some (b,u) => if t ≤ u then some (a,t) else some (b,u)
    ⟨best,x.steps+z.steps+1⟩

theorem selectRows_val {A : Type} (f : A → Work (Option ℚ)) (ls : List A) :
    (selectRows f ls).val = (Growth.Next.scan (fun a => (f a).val) ls).1 := by
  induction ls with
  | nil => rfl
  | cons a tail ih => simp [selectRows,Growth.Next.scan,ih]; rfl

theorem selectRows_bound {A : Type} (f : A → Work (Option ℚ)) (ls : List A) (N : ℕ)
    (h : ∀ a ∈ ls, (f a).steps ≤ N) : (selectRows f ls).steps ≤ ls.length*(N+1) := by
  induction ls with
  | nil => simp [selectRows]
  | cons a tail ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [selectRows,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def selectEvent (g : Graph V E) (a : PackedProfile V) (c : E → ℚ) (β : V → ℚ) (Q : Finset V) (flag : Bool)
    (edges : List E) : Work (Option ((E ⊕ V) × ℚ)) := selectRows (candidateWork g a c β Q flag) (order edges a.vertices)

/-- This counted scan selects exactly the event used by the executable
growth. -/
theorem selectEvent_spec (h : PackedOK s a) (hv : ∀ v, v ∈ a.vertices) (edges : List E) :
    (selectEvent g a c β Q flag edges).val =
      (select c β (sparseTable (orderedRates s a.vertices hv).val) edges a.vertices).1 := by
  rw [selectEvent,selectRows_val,select]
  congr 2
  funext row
  exact h.candidate_val hv row

theorem selectEvent_bound (h : PackedOK s a) (edges : List E) :
    (selectEvent g a c β Q flag edges).steps ≤
      (edges.length+Fintype.card V)*(candidateCap (Fintype.card V)+1) := by
  have hh := selectRows_bound (candidateWork g a c β Q flag) (order edges a.vertices) _ (fun row _ => h.candidate_cost row)
  simpa [selectEvent,order,h.v_length] using hh

/-- Count a table construction, using each computed row once. -/
def mapRows {A B : Type} (f : A → Work B) : List A → Work (List B)
  | [] => ⟨[],0⟩
  | a :: tail =>
    let x := f a
    let rest := mapRows f tail
    ⟨x.val::rest.val,x.steps+rest.steps+1⟩

theorem mapRows_val {A B : Type} (f : A → Work B) (ls : List A) :
    (mapRows f ls).val = ls.map (fun x => (f x).val) := by
  induction ls with
  | nil => rfl
  | cons a tail ih => simp [mapRows,ih]

theorem mapRows_bound {A B : Type} (f : A → Work B) (ls : List A) (N : ℕ)
    (h : ∀ a ∈ ls, (f a).steps ≤ N) : (mapRows f ls).steps ≤ ls.length*(N+1) := by
  induction ls with
  | nil => simp [mapRows]
  | cons a tail ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [mapRows,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def timeRow (a : PackedProfile V) (t : ℚ) (C : Finset V) : Work (Finset V × ℚ) :=
  let x := lookup a.elapsed C
  let r := rateTime a C
  ⟨(C,x.val+t*r.val),x.steps+r.steps+2⟩

def growRow (a : PackedProfile V) (β : V → ℚ) (Q : Finset V) (flag : Bool) (t : ℚ) (C : Finset V) : Work (Finset V × ℚ) :=
  let x := lookup a.grow C
  let r := rateGrow a β Q flag C
  ⟨(C,x.val+t*r.val),x.steps+r.steps+2⟩

def payRow (a : PackedProfile V) (β : V → ℚ) (Q : Finset V) (t : ℚ) (key : Finset V × V) : Work ((Finset V × V) × ℚ) :=
  let x := lookup a.pay key
  let r := ratePay a β Q key.1 key.2
  ⟨(key,x.val+t*r.val),x.steps+r.steps+2⟩

/-- Materialize all updated profile entries on the new history support,
with the old rate profile. The lists rs, ps come from the actual merged
or unchanged forest. -/
def updatePack (a : PackedProfile V) (β : V → ℚ) (Q : Finset V) (flag : Bool) (t : ℚ)
    (rs ps : List (Finset V)) : Work (PackedProfile V) :=
  let elapsed := mapRows (timeRow a t) rs
  let grow := mapRows (growRow a β Q flag t) rs
  let pay := mapRows (payRow a β Q t) (rs.product a.vertices)
  ⟨⟨rs,ps,a.vertices,elapsed.val,grow.val,pay.val⟩,elapsed.steps+grow.steps+pay.steps⟩

def updateCap (n : ℕ) := 2*n*(4*n+rateCap n+3)+2*n*(4*n+rateCap n+3)+2*n*n*(4*n*n+rateCap n+3)

/-- The arithmetic profile update in the growth transition is exactly
the counted materialized update. -/
theorem updatePack_spec (h : PackedOK s a) (hv : ∀ v, v ∈ a.vertices)
    (z : Run g Q flag c β) (t : ℚ) (ht : 0 ≤ t)
    (hu : z.p = s.p.add (orderedRates s a.vertices hv).val.q t ht)
    (rs ps : List (Finset V)) (hr : rs.toFinset = z.f.fam) (hrN : rs.Nodup)
    (hp : ps.toFinset = z.f.P) (hpN : ps.Nodup) :
    PackedOK z (updatePack a β Q flag t rs ps).val := by
  refine ⟨hr,hrN,hp,hpN,h.v,h.vN,?_,?_,?_⟩
  · change (mapRows (timeRow a t) rs).val = rs.map (fun C => (C,z.p.elapsed C))
    rw [mapRows_val,hu]
    simp [timeRow,h.time_val,h.rateTime_val hv,Profile.add]
  · change (mapRows (growRow a β Q flag t) rs).val = rs.map (fun C => (C,z.p.grow C))
    rw [mapRows_val,hu]
    simp [growRow,h.act_val,h.rateGrow_val hv,Profile.add]
  · change (mapRows (payRow a β Q t) (rs.product a.vertices)).val = _
    rw [mapRows_val,hu]
    simp [updatePack,payRow,h.pay_val,h.ratePay_val hv,Profile.add]

theorem updatePack_bound (h : PackedOK s a) (t : ℚ) (rs ps : List (Finset V))
    (hr : rs.length ≤ 2*Fintype.card V) :
    (updatePack a β Q flag t rs ps).steps ≤ updateCap (Fintype.card V) := by
  let n := Fintype.card V
  have h1 (C : Finset V) : (timeRow a t C).steps ≤ 4*n+rateCap n+2 :=
    Nat.add_le_add_right (Nat.add_le_add (h.time_cost C) (h.rateTime_cost C)) 2
  have h2 (C : Finset V) : (growRow a β Q flag t C).steps ≤ 4*n+rateCap n+2 :=
    Nat.add_le_add_right (Nat.add_le_add (h.act_cost C) (h.rateGrow_cost C)) 2
  have h3 (p : Finset V × V) : (payRow a β Q t p).steps ≤ 4*n*n+rateCap n+2 :=
    Nat.add_le_add_right (Nat.add_le_add (h.pay_cost p.1 p.2) (h.ratePay_cost p.1 p.2)) 2
  have he := (mapRows_bound _ rs _ (fun C _ => h1 C)).trans (Nat.mul_le_mul_right _ hr)
  have hg := (mapRows_bound _ rs _ (fun C _ => h2 C)).trans (Nat.mul_le_mul_right _ hr)
  have hp := mapRows_bound _ (rs.product a.vertices) _ (fun p _ => h3 p)
  change _ ≤ (rs ×ˢ a.vertices).length*(4*n*n+rateCap n+2+1) at hp
  rw [List.length_product,h.v_length] at hp
  have hp' := hp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr))
  exact Nat.add_le_add (Nat.add_le_add he hg) hp'

/-- Recover a state with lookup closures over the calculated rows. The
proof equality shows that this replaces, rather than adds, a duplicate
snapshot computation. -/
def restoreProfile (h : PackedOK s a) : {p : Profile Q flag // p = s.p} := by
  let elapsed := fun C => (lookup a.elapsed C).val
  let grow := fun C => (lookup a.grow C).val
  let pay := fun C v => (lookup a.pay (C,v)).val
  have he : elapsed = s.p.elapsed := funext h.time_val
  have hg : grow = s.p.grow := funext h.act_val
  have hp : pay = s.p.pay := funext fun C => funext (h.pay_val C)
  let out : Profile Q flag := ⟨elapsed,grow,pay,by rw [he]; exact s.p.equal,
    by rw [hg]; exact s.p.nonneg, by rw [he,hg]; exact s.p.short,
    by rw [hp,hg]; exact s.p.paid,by rw [hp]; exact s.p.positive,
    by rw [hp]; exact s.p.outside,by rw [hg]; exact s.p.inactive⟩
  refine ⟨out,?_⟩
  cases hs : s.p
  simp [out,he,hg,hp,hs]

def restoreRun (h : PackedOK s a) : {z : Run g Q flag c β // z = s} := by
  let p := restoreProfile h
  have hp := p.property
  let z : Run g Q flag c β := ⟨s.f,p.val,by rw [hp]; exact s.support,
    by rw [hp]; exact s.budget,by rw [hp]; exact s.load,by rw [hp]; exact s.tight,
    by rw [hp]; exact s.frozen⟩
  refine ⟨z,?_⟩
  cases s
  simp_all [z]

def arithmeticCap (V E : Type) [Fintype V] [Fintype E] (edges : List E) : ℕ :=
  (edges.length+Fintype.card V)*(candidateCap (Fintype.card V)+1)+updateCap (Fintype.card V)

/-- The arithmetic replay returns the normal checked growth output and
its measured primitive row-operation count. Forest record updates are
separate from this count. -/
structure CountedOutput (edges : List E) (vs : List V) (u : State g Q flag c β) (j : ℕ) where
  out : Output edges vs u j
  arithmeticSteps : ℕ
  bound : arithmeticSteps ≤ (out.k+1)*arithmeticCap V E edges

/-- An executable growth loop that evaluates each resource query and each
old-rate arithmetic update through the counted packed-profile program.
The state uses the resulting packed rows as its actual lookup closures. -/
def executeCounted (edges : List E) (ce : ∀ e, e ∈ edges)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (u : State g Q flag c β) (p : PackedProfile V) (hp : PackedOK u.run p)
    (j : ℕ) (tr : Trail j u.run) : CountedOutput edges p.vertices u j := by
  have hv : ∀ v, v ∈ p.vertices := by intro v; rw [← List.mem_toFinset,hp.v]; simp
  let d := orderedRates u.run p.vertices hv
  let a := sparseTable d.val
  have cur : Current d.val a := sparse_current d.val
  let chosen := selectEvent g p c β Q flag edges
  have sel : chosen.val = (select c β a edges p.vertices).1 := selectEvent_spec hp hv edges
  have hcount := selectEvent_bound hp edges
  match h : chosen.val with
  | none =>
    let f := finishAt d.val (cur.stop ce hv (sel.symm.trans h)).2 conn base
    let out : Output edges p.vertices u j := ⟨f.val,u.forest,f.property.2.2.2.trans u.same,0,
      (select c β a edges p.vertices).2 + tableTerms u.run,
      .stop tr d.val d.property (sel.symm.trans h) f.property⟩
    exact ⟨out,chosen.steps,by simp [out,arithmeticCap]; exact hcount.trans (Nat.le_add_right _ _)⟩
  | some (i,t) =>
    let z := progress cur ce hv (sel.symm.trans h) tr
    let rs := z.val.forest.regionList p.vertices hv
    let ps := z.val.forest.parts p.vertices
    have hr : rs.toFinset = z.val.run.f.fam := by ext C; simp [rs,z.val.forest.regionList_mem p.vertices hv,z.val.same]
    have hs : ps.toFinset = z.val.run.f.P := by ext C; simp [ps,z.val.forest.parts_mem p.vertices hv,z.val.same]
    have hrN : rs.Nodup := z.val.forest.regionList_nodup p.vertices hv
    have hsN : ps.Nodup := z.val.forest.parts_nodup p.vertices
    have ht : 0 ≤ t := by obtain ⟨ht,_⟩ := z.property.2.2; exact ht
    have heq : z.val.run.p = u.run.p.add d.val.q t ht := by obtain ⟨_,he⟩ := z.property.2.2; exact he
    let updated := updatePack p β Q flag t rs ps
    have good : PackedOK z.val.run updated.val := updatePack_spec hp hv _ t ht heq rs ps hr hrN hs hsN
    let restored := restoreRun good
    let u' : State g Q flag c β := ⟨restored.val,z.val.forest,(congrArg Run.f restored.property).trans z.val.same⟩
    have same : u'.run = z.val.run := restored.property
    have hp' : PackedOK u'.run updated.val := by rw [same]; exact good
    have dec : u'.run.potential < u.run.potential := by rw [same]; exact z.property.1
    have trail : Trail (j+1) u'.run := by rw [same]; exact z.property.2.1
    have upd : ∃ ht : 0 ≤ t, u'.run.p = u.run.p.add d.val.q t ht := by rw [same]; exact z.property.2.2
    let next := executeCounted edges ce conn base u' updated.val hp' (j+1) trail
    let out : Output edges p.vertices u j := ⟨next.out.finished,next.out.forest,next.out.same,next.out.k+1,
      (select c β a edges p.vertices).2 + tableTerms u.run + next.out.inspections,
      .step tr d.val d.property (sel.symm.trans h) dec upd next.out.execution⟩
    have hlen : rs.length ≤ 2*Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hrN,hr]
      exact z.val.run.f.sizes.1.trans' (Nat.le_add_right _ _)
    have hwork := updatePack_bound hp t rs ps hlen
    refine ⟨out,chosen.steps+updated.steps+next.arithmeticSteps,?_⟩
    have hbound := next.bound
    change chosen.steps ≤ _ at hcount
    change updated.steps ≤ _ at hwork
    change chosen.steps+updated.steps+next.arithmeticSteps ≤ (next.out.k+1+1)*arithmeticCap V E edges
    rw [Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add (Nat.add_le_add hcount hwork) hbound).trans_eq (Nat.add_comm _ _)
termination_by u.run.potential
decreasing_by exact dec

/-- Complete counted arithmetic growth from the initial base partition. -/
def fullCounted (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ)
    (edges : List E) (vertices : List V) (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices) (nv : vertices.Nodup)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (hc : ∀ e, 0 ≤ c e) (hb : ∀ v, 0 ≤ β v) :
    Σ u : State g Q flag c β, CountedOutput edges vertices u 0 :=
  let u := State.initial g Q flag c β base hc hb
  let p := packState u.val vertices cv
  ⟨u.val,executeCounted edges ce conn base u.val p (packState_ok u.val vertices cv nv) 0 (.start u.val.run u.property)⟩

theorem CountedOutput.polynomial {edges : List E} {vs : List V} {u : State g Q flag c β} {j : ℕ}
    (o : CountedOutput edges vs u j) :
    o.arithmeticSteps ≤ (2*Fintype.card V+1)*arithmeticCap V E edges :=
  o.bound.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right o.out.count.1 1))

end PCTSP.ExecutableGrowthV8.Counted
