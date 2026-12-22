module

public import PCTSP.RuntimeStrongGrowthV10

@[expose] public section

/-! Row-operation instrumentation of the actual unguarded tape step.
As in GrowthCountV8, a row inspection, primitive mask operation, or
rational operation is charged as one. In particular lengths of numerator
and denominator encodings never enter the arithmetic count. -/
namespace PCTSP.RuntimeGrowthTape.Counted
open ExecutableGrowthV8.Counted RuntimeGraphOps
set_option maxHeartbeats 1500000

def nr (z : Current) := (rows z.2).length
def nv (z : Current) := n z.1
def ne (z : Current) := m z.1

def spentW (z : Current) (i : ℕ) : Work ℚ :=
  sumRows (fun r => ⟨(payment r).getD i 0,1⟩) (rows z.2)

def loadW (z : Current) (i : ℕ) : Work ℚ :=
  sumRows (fun r => ⟨if cross z.1 (region r) i then grow r else 0,1⟩) (rows z.2)

@[simp] theorem spentW_val (z : Current) (i : ℕ) :
    (spentW z i).val = spent z i := by simp [spentW,spent,sumRows_val]
@[simp] theorem loadW_val (z : Current) (i : ℕ) :
    (loadW z i).val = load z i := by simp [loadW,load,sumRows_val]

theorem spentW_bound (z : Current) (i : ℕ) :
    (spentW z i).steps ≤ 2*nr z := by
  simpa [spentW,nr,Nat.mul_comm] using sumRows_bound
    (fun r => ⟨(payment r).getD i 0,1⟩) (rows z.2) 1 (by simp)

theorem loadW_bound (z : Current) (i : ℕ) :
    (loadW z i).steps ≤ 2*nr z := by
  simpa [loadW,nr,Nat.mul_comm] using sumRows_bound
    (fun r => ⟨if cross z.1 (region r) i then grow r else 0,1⟩) (rows z.2) 1 (by simp)

def payerW (z : Current) (r : Row) : Work (Option ℕ) :=
  findRows (fun i =>
    let t := spentW z i
    ⟨(region r).getD i false && decide (t.val < z.1.2.2.getD i 0), t.steps+3⟩)
    (List.range (nv z))

@[simp] theorem payerW_val (z : Current) (r : Row) : (payerW z r).val = payer z r := by
  simp [payerW,payer,nv,findRows_val]

def payCap (n r : ℕ) := n*(2*r+4)+2

theorem payerW_bound (z : Current) (r : Row) : (payerW z r).steps ≤ payCap (nv z) (nr z)-2 := by
  have hh := findRows_bound (fun i =>
    let t := spentW z i
    ⟨(region r).getD i false && decide (t.val < z.1.2.2.getD i 0), t.steps+3⟩)
    (List.range (nv z)) (2*nr z+3)
    (by intro i hi; exact Nat.add_le_add_right (spentW_bound z i) 3)
  simpa [payerW,payCap] using hh

def payChoiceW (z : Current) (r : Row) : Work (Option ℕ) :=
  if debit z r then
    let t := payerW z r
    ⟨t.val,t.steps+2⟩
  else ⟨none,2⟩

@[simp] theorem payChoiceW_val (z : Current) (r : Row) :
    (payChoiceW z r).val = payChoice z r := by
  unfold payChoiceW payChoice
  split <;> simp

theorem payChoiceW_bound (z : Current) (r : Row) :
    (payChoiceW z r).steps ≤ payCap (nv z) (nr z) := by
  unfold payChoiceW
  have hh := payerW_bound z r
  unfold payCap at *
  split <;> simp <;> omega

def activeW (z : Current) (r : Row) : Work Bool :=
  let t := payChoiceW z r
  ⟨t.val.isSome || (live r && !maskDisjoint (region r) z.1.1.1.2 && z.1.1.2),t.steps+2⟩

@[simp] theorem activeW_val (z : Current) (r : Row) : (activeW z r).val = active z r := by
  simp [activeW,active]

theorem activeW_bound (z : Current) (r : Row) :
    (activeW z r).steps ≤ payCap (nv z) (nr z)+2 :=
  Nat.add_le_add_right (payChoiceW_bound z r) _

def payRateW (z : Current) (i : ℕ) : Work ℚ :=
  sumRows (fun r =>
    let t := payChoiceW z r
    ⟨if t.val = some i then 1 else 0,t.steps+1⟩) (rows z.2)

def edgeRateW (z : Current) (i : ℕ) : Work ℚ :=
  sumRows (fun r =>
    let t := activeW z r
    ⟨if t.val && cross z.1 (region r) i then 1 else 0,t.steps+1⟩) (rows z.2)

@[simp] theorem payRateW_val (z : Current) (i : ℕ) :
    (payRateW z i).val = payRate z i := by simp [payRateW,payRate,sumRows_val]
@[simp] theorem edgeRateW_val (z : Current) (i : ℕ) :
    (edgeRateW z i).val = edgeRate z i := by simp [edgeRateW,edgeRate,sumRows_val]

def rateCap (n r : ℕ) := r*(payCap n r+4)

theorem payRateW_bound (z : Current) (i : ℕ) :
    (payRateW z i).steps ≤ rateCap (nv z) (nr z) := by
  have hh := sumRows_bound (fun r =>
    let t := payChoiceW z r
    ⟨if t.val = some i then 1 else 0,t.steps+1⟩) (rows z.2) (payCap (nv z) (nr z)+1)
    (by intro r hr; exact Nat.add_le_add_right (payChoiceW_bound z r) 1)
  exact hh.trans (Nat.mul_le_mul_left _ (by omega))

theorem edgeRateW_bound (z : Current) (i : ℕ) :
    (edgeRateW z i).steps ≤ rateCap (nv z) (nr z) := by
  have hh := sumRows_bound (fun r =>
    let t := activeW z r
    ⟨if t.val && cross z.1 (region r) i then 1 else 0,t.steps+1⟩) (rows z.2) (payCap (nv z) (nr z)+2+1)
    (by intro r hr; exact Nat.add_le_add_right (activeW_bound z r) 1)
  exact hh

def edgeCandidateW (z : Current) (i : ℕ) : Work (List Event) :=
  let c := z.1.2.1.getD i 0
  let l := loadW z i
  let d := edgeRateW z i
  ⟨if separated z i && decide (l.val = c) then [((true,i),0)]
    else if 0 < d.val then [((true,i),(c-l.val)/d.val)] else [],
    l.steps+d.steps+nr z+5⟩

def vertexCandidateW (z : Current) (i : ℕ) : Work (List Event) :=
  let d := payRateW z i
  let l := spentW z i
  ⟨if 0 < d.val then [((false,i),(z.1.2.2.getD i 0-l.val)/d.val)] else [],
    d.steps+l.steps+4⟩

@[simp] theorem edgeCandidateW_val (z : Current) (i : ℕ) :
    (edgeCandidateW z i).val = edgeCandidate z i := by simp [edgeCandidateW,edgeCandidate]
@[simp] theorem vertexCandidateW_val (z : Current) (i : ℕ) :
    (vertexCandidateW z i).val = vertexCandidate z i := by simp [vertexCandidateW,vertexCandidate]

def candCap (n r : ℕ) := rateCap n r+3*r+5

theorem edgeCandidateW_bound (z : Current) (i : ℕ) :
    (edgeCandidateW z i).steps ≤ candCap (nv z) (nr z) := by
  have h := loadW_bound z i
  have hd := edgeRateW_bound z i
  simp only [edgeCandidateW,candCap]
  omega

theorem vertexCandidateW_bound (z : Current) (i : ℕ) :
    (vertexCandidateW z i).steps ≤ candCap (nv z) (nr z) := by
  have h := spentW_bound z i
  have hd := payRateW_bound z i
  simp only [vertexCandidateW,candCap]
  omega

def candidatesW (z : Current) : Work (List Event) :=
  let a := mapRows (edgeCandidateW z) (List.range (ne z))
  let b := mapRows (vertexCandidateW z) (List.range (nv z))
  ⟨a.val.flatten++b.val.flatten,a.steps+b.steps+ne z+nv z⟩

@[simp] theorem candidatesW_val (z : Current) :
    (candidatesW z).val = candidates z := by
  simp [candidatesW,candidates,ne,nv,mapRows_val,List.flatMap]

theorem candidatesW_bound (z : Current) :
    (candidatesW z).steps ≤ (ne z+nv z)*(candCap (nv z) (nr z)+2) := by
  have h := mapRows_bound (edgeCandidateW z) (List.range (ne z)) _ (fun i _ => edgeCandidateW_bound z i)
  have hd := mapRows_bound (vertexCandidateW z) (List.range (nv z)) _ (fun i _ => vertexCandidateW_bound z i)
  simp only [List.length_range,Nat.mul_add,Nat.mul_one] at h hd
  simp only [candidatesW]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

private theorem flatMap_len {A B : Type} (ls : List A) (f : A → List B)
    (h : ∀ a ∈ ls, (f a).length ≤ 1) : (ls.flatMap f).length ≤ ls.length := by
  induction ls with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

theorem candidates_len (z : Current) : (candidates z).length ≤ ne z+nv z := by
  unfold candidates
  rw [List.length_append]
  apply Nat.add_le_add
  · have h := flatMap_len (List.range (m z.1)) (edgeCandidate z) (by intro i hi; unfold edgeCandidate; dsimp only; split <;> simp; split <;> simp)
    simpa [ne] using h
  · have h := flatMap_len (List.range (n z.1)) (vertexCandidate z) (by intro i hi; unfold vertexCandidate; dsimp only; split <;> simp)
    simpa [nv] using h

/-- Probe every competing event when necessary. This executes the same
quadratic predicate as the native tie-breaking search. -/
def chooseW (rs : List Event) : Work (Option Event) :=
  findRows (fun a =>
    let t := findRows (fun b => ⟨decide (b.2 < a.2),1⟩) rs
    ⟨!t.val.isSome,t.steps+1⟩) rs

private theorem any_find {A : Type} (ls : List A) (f : A → Bool) :
    (ls.find? f).isSome = ls.any f := by
  induction ls with
  | nil => rfl
  | cons a t ih =>
    cases h : f a <;> simp [List.find?,h,ih]

@[simp] theorem chooseW_val (rs : List Event) : (chooseW rs).val = choose rs := by
  simp [chooseW,choose,findRows_val,any_find]

theorem chooseW_bound (rs : List Event) :
    (chooseW rs).steps ≤ rs.length*(2*rs.length+2) := by
  exact findRows_bound _ rs (2*rs.length+1) (by
    intro a ha
    have h := findRows_bound (fun b => ⟨decide (b.2 < a.2),1⟩) rs 1 (by simp)
    simp only
    omega)

def advanceRowW (z : Current) (t : ℚ) (r : Row) : Work Row :=
  let a := activeW z r
  let ps := mapRows (fun i =>
    let d := payChoiceW z r
    ⟨(payment r).getD i 0 + (if d.val = some i then t else 0),d.steps+2⟩) (List.range (nv z))
  ⟨(r.1,(elapsed r + (if live r then t else 0),(grow r + (if a.val then t else 0),ps.val))),
    a.steps+ps.steps+2⟩

@[simp] theorem advanceRowW_val (z : Current) (t : ℚ) (r : Row) :
    (advanceRowW z t r).val = advanceRow z t r := by
  simp [advanceRowW,advanceRow,nv,mapRows_val]

def advCap (n r : ℕ) := payCap n r+n*(payCap n r+3)+4

theorem advanceRowW_bound (z : Current) (t : ℚ) (r : Row) :
    (advanceRowW z t r).steps ≤ advCap (nv z) (nr z) := by
  have h := activeW_bound z r
  have h' := mapRows_bound (fun i =>
    let d := payChoiceW z r
    ⟨(payment r).getD i 0+(if d.val = some i then t else 0),d.steps+2⟩) (List.range (nv z))
    (payCap (nv z) (nr z)+2) (by intro i hi; exact Nat.add_le_add_right (payChoiceW_bound z r) 2)
  simp only [List.length_range] at h'
  rw [show payCap (nv z) (nr z)+2+1 = payCap (nv z) (nr z)+3 by omega] at h'
  simp only [advanceRowW,advCap]
  omega

def performW (z : Current) (a : Event) : Work State :=
  let rs := mapRows (advanceRowW z a.2) (rows z.2)
  ⟨if a.1.1 then let h := merger z a.1.2; ((mergeRows z.1 rs.val h,log z.2++[h]),false)
    else ((rs.val,log z.2),false),
    rs.steps+4*nr z+nv z+(log z.2).length+4⟩

@[simp] theorem performW_val (z : Current) (a : Event) :
    (performW z a).val = perform z a := by
  simp [performW,perform,mapRows_val]

def performCap (n r l : ℕ) := r*(advCap n r+1)+4*r+n+l+4

theorem performW_bound (z : Current) (a : Event) :
    (performW z a).steps ≤ performCap (nv z) (nr z) (log z.2).length := by
  have h := mapRows_bound (advanceRowW z a.2) (rows z.2) _ (fun r _ => advanceRowW_bound z a.2 r)
  simp only [performW,performCap,nr] at *
  omega

def stepW (z : Current) : Work State :=
  if z.2.2 then ⟨z.2,1⟩ else
    let cs := candidatesW z
    let ch := chooseW cs.val
    match ch.val with
    | none => ⟨(z.2.1,true),cs.steps+ch.steps+1⟩
    | some a => let t := performW z a; ⟨t.val,cs.steps+ch.steps+t.steps+1⟩

@[simp] theorem stepW_val (z : Current) : (stepW z).val = step z := by
  unfold stepW step
  split
  · rfl
  · simp only [candidatesW_val,chooseW_val]
    split <;> rename_i hh <;> simp [hh]

def stepCap (n m r l : ℕ) :=
  (m+n)*(candCap n r+2)+(m+n)*(2*(m+n)+2)+performCap n r l+1

theorem stepW_bound (z : Current) :
    (stepW z).steps ≤ stepCap (nv z) (ne z) (nr z) (log z.2).length := by
  have h := candidatesW_bound z
  have hlen : (candidatesW z).val.length ≤ ne z+nv z := by rw [candidatesW_val]; exact candidates_len z
  have hc := (chooseW_bound (candidatesW z).val).trans
    (Nat.mul_le_mul hlen (by omega : 2*(candidatesW z).val.length+2 ≤ 2*(ne z+nv z)+2))
  unfold stepW stepCap
  split
  · change 1 ≤ _; omega
  · dsimp only
    split
    · simp only; omega
    · rename_i a ha
      have hp := performW_bound z a
      simp only; omega

theorem stepCap_mono (n m : ℕ) {r r' l l' : ℕ} (hr : r ≤ r') (hl : l ≤ l') :
    stepCap n m r l ≤ stepCap n m r' l' := by
  unfold stepCap candCap rateCap payCap performCap advCap
  gcongr <;> unfold payCap <;> gcongr

def iterateW (p : Input) : ℕ → Work State
  | 0 => ⟨initial p,0⟩
  | j+1 =>
    let a := iterateW p j
    let b := stepW (p,a.val)
    ⟨b.val,a.steps+b.steps⟩

theorem iterateW_val (p : Input) (j : ℕ) :
    (iterateW p j).val = ((fun s => step (p,s))^[j] (initial p)) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [iterateW,ih,Function.iterate_succ_apply']

theorem iterateW_bound (p : Input) (r l : ℕ) (j : ℕ)
    (h : ∀ i < j, (rows ((iterateW p i).val)).length ≤ r ∧ (log ((iterateW p i).val)).length ≤ l) :
    (iterateW p j).steps ≤ j*stepCap (n p) (m p) r l := by
  induction j with
  | zero => simp [iterateW]
  | succ j ih =>
    have h' := ih (fun i hi => h i (by omega))
    have hj := h j (by omega)
    have hb := (stepW_bound (p,(iterateW p j).val)).trans (stepCap_mono (n p) (m p) hj.1 hj.2)
    simp only [iterateW,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add h' hb

end PCTSP.RuntimeGrowthTape.Counted

namespace PCTSP.RuntimeGrowthTape.Counted
open ExecutableGrowthV8.Counted Finset Growth
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)
local notation "inp" => packInput v e g Q flag c β

def fullW (p : Input) : Work State := iterateW p (iterations p)

/-- The literal counted unguarded tape executes the same valid algorithm
as the original native growth, using a strongly polynomial number of
primitive row/arithmetic operations. All intermediate tapes obey the
polynomial bit-size cap from the earlier exact trace analysis. -/
theorem fullW_spec
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty) (base : Q.Nonempty)
    (hc : ∀ a, 0 ≤ c a) (hb : ∀ a, 0 ≤ β a) :
    (fullW inp).val = full inp ∧
      (fullW inp).steps ≤ (2*N+1)*stepCap N M (2*N) (2*N) := by
  constructor
  · rw [fullW,iterateW_val]
    exact fullUnguarded_eq v e conn base hc hb
  · have h := iterateW_bound inp (2*N) (2*N) (iterations inp) (by
      intro i hi
      rw [iterateW_val]
      have h := unguarded_prefix_bounds (flag := flag) v e conn base hc hb i
      exact ⟨h.2.1,h.2.2⟩)
    simpa [fullW,iterations,n_packInput,m_packInput] using h

#print axioms fullW_spec
end PCTSP.RuntimeGrowthTape.Counted
