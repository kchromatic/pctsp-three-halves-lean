module

public import PCTSP.Result

@[expose] public section

/-! Section 6.3. Constant budgets and an instance attaining the bound. -/

namespace PCTSP.Tightness
open Finset Model

/-- The vertexwise comparison in the two estimates. -/
def Works (ρ ν : ℚ) : Prop :=
  ∀ y : ℚ, 0 ≤ y → y ≤ 1 →
    4 * ρ * (1-y) ≤ 3/2 * (1-y) ∧
    max (4*ν) 1 - (ν+2*ρ)*y ≤ 3/2 * (1-y)

theorem forced (ρ ν : ℚ) : Works ρ ν ↔ ρ = 3/8 ∧ ν = 1/4 := by
  constructor
  · intro h
    have ha := (h 0 le_rfl (by norm_num)).1
    have hb := (h 1 (by norm_num) le_rfl).2
    have hc := le_max_left (4*ν) 1
    have hd := le_max_right (4*ν) 1
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩ y _ hy
    norm_num
    linarith

def line : Graph Bool Unit := ⟨fun _ => false, fun _ => true⟩
def travel (p : ℚ) : Unit → ℚ := fun _ => 3*p/4
def prize (p : ℚ) : Bool → ℚ := fun v => if v then p else 0
def budget (p : ℚ) := fun v => 3 * prize p v / 8

theorem bool_univ : (univ : Finset Bool) = {false,true} := by
  ext b; cases b <;> simp

theorem bool_cases (S : Finset Bool) :
    S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = univ := by
  by_cases a : false ∈ S <;> by_cases b : true ∈ S
  · exact .inr (.inr (.inr (eq_univ_of_forall (by intro v; cases v <;> assumption))))
  · right
    left
    ext v; cases v <;> simp [a,b]
  · right; right; left
    ext v; cases v <;> simp [a,b]
  · left
    ext v; cases v <;> simp [a,b]

theorem connected : Connected line := by
  intro S hs hn
  rcases bool_cases S with rfl|rfl|rfl|rfl
  · simp at hs
  · exact ⟨(),by simp [line,Graph.cut]⟩
  · exact ⟨(),by simp [line,Graph.cut]⟩
  · exact False.elim (hn rfl)

theorem cut_true : line.cut {true} = {()} := by ext; simp [line,Graph.cut]
theorem cut_false : line.cut {false} = {()} := by ext; simp [line,Graph.cut]

theorem stay_cost (p : ℚ) : value (travel p) (prize p) {false} 0 = p := by
  simp [value,cost,counts,Fintype.sum_bool,prize]

theorem lp_lower {p : ℚ} (hp : 0 < p) {x : Unit → ℚ} {y : Bool → ℚ}
    (h : Feasible line false x y) : p ≤ lp (travel p) (prize p) y x := by
  have hc := h.hcut {true} (by simp) true (by simp)
  rw [cut_true,mass,sum_singleton] at hc
  simp [lp,cost,Fintype.sum_bool,travel,prize]
  linarith only [mul_le_mul_of_nonneg_left hc hp.le,mul_nonneg hp.le (h.hy0 true)]

theorem stay_optimal {p : ℚ} (hp : 0 < p) :
    Walk line false false {false} 0 ∧ value (travel p) (prize p) {false} 0 = p ∧
    Feasible line false (counts 0) (ind {false}) ∧
    lp (travel p) (prize p) (ind {false}) (counts 0) = p ∧
    (∀ x y, Feasible line false x y → p ≤ lp (travel p) (prize p) y x) ∧
    (∀ W n, Walk line false false W n → p ≤ value (travel p) (prize p) W n) := by
  have hw : Walk line false false {false} 0 := Walk.stay _
  refine ⟨hw,stay_cost p,hw.tour.feasible,by rw [lp_value,stay_cost],
    fun _ _ h => lp_lower hp h,?_⟩
  intro W n h
  rw [← lp_value]
  exact lp_lower hp h.tour.feasible

/-- Growth records of the two singletons and their union. Both singletons
grow for 3p/8; the union has zero lifetime. -/
def fam : Finset (Finset Bool) := {univ,{false},{true}}
def duration (p : ℚ) (S : Finset Bool) := if S = univ then 0 else 3*p/8
def pay (p : ℚ) (S : Finset Bool) (v : Bool) :=
  if S = {true} ∧ v = true then 3*p/8 else 0

theorem single_history : Scan.History line {false} univ {()} fam := by
  have h := Scan.History.merge
    (Scan.History.start (g := line) (Q := {false}) {false} (.inl (Subset.refl _)))
    (Scan.History.start {true} (.inr (by simp))) (by simp) ()
    (.inl ⟨by simp [line], by simp [line]⟩)
  rw [show ({false} : Finset Bool) ∪ {true} = univ by decide,
    show (∅ : Finset Unit) ∪ ∅ = ∅ by simp,
    show ({{false}} : Finset (Finset Bool)) ∪ {{true}} = {{false},{true}} by decide] at h
  exact h

theorem simultaneous (p : ℚ) :
    (∑ S ∈ fam, pay p S true) = budget p true ∧
    travel p () = ∑ S ∈ fam, if () ∈ line.cut S then duration p S else 0 := by
  have hu : (univ : Finset Bool) ∉ ({ {false}, {true} } : Finset (Finset Bool)) := by decide
  have ha : ({false} : Finset Bool) ≠ univ := by decide
  have hb : ({true} : Finset Bool) ≠ univ := by decide
  constructor
  · simp [fam,hu,pay,budget,prize,Ne.symm hb]
  · unfold fam
    rw [sum_insert hu,sum_pair (by decide : ({false} : Finset Bool) ≠ {true})]
    simp only [travel,duration,ha,hb,cut_false,cut_true,mem_singleton,ite_true,ite_false]
    split <;> ring

theorem line_parity : Join line univ {()} := by
  intro S
  rcases bool_cases S with rfl|rfl|rfl|rfl
  · simp [Graph.cut]
  · simp [cut_false]
  · simp [cut_true]
  · rw [show line.cut univ = ∅ by ext; simp [Graph.cut]]
    decide

theorem rescans (R : Finset Bool) (hr : false ∈ R) :
    Nonempty (First.Rescan line fam univ R {()}) := by
  obtain ⟨L,hl,u,q,_⟩ := single_history.scan R (singleton_subset_iff.mpr hr)
    (fun h => disjoint_left.mp h (mem_univ _) hr)
  exact ⟨⟨L,u,hl,q.guard.ends,q.rooted.reach,q.guard.one,
    fun S hs h => q.guard.zero S hs (fun j => h j.symm)⟩⟩

theorem trace {p : ℚ} (hp : 0 < p) :
    ∃ tr : First.Trace line false (travel p) (budget p) univ univ {()},
      tr.fam = fam ∧ tr.grow = duration p ∧ tr.elapsed = duration p ∧ tr.pay = pay p := by
  obtain ⟨L,_,u,q,all⟩ := single_history.scan {false} (Subset.refl _)
    (fun h => disjoint_left.mp h (mem_univ false) (mem_singleton_self false))
  have he := all (by simp)
  subst L
  have ha : ({false} : Finset Bool) ≠ univ := by decide
  have hb : ({true} : Finset Bool) ≠ univ := by decide
  have hu : (univ : Finset Bool) ∉ ({ {false}, {true} } : Finset (Finset Bool)) := by decide
  have hh (e : Unit) : travel p e =
      ∑ S ∈ fam, if e ∈ line.cut S then duration p S else 0 := (simultaneous p).2
  refine ⟨⟨fam,duration p,duration p,pay p,u,?_,?_,fun _ _ => le_rfl,
    fun e => (hh e).ge,fun e _ => hh e,?_,?_,?_,?_,?_,?_,
    mem_univ _,q.rooted.supp,Subset.refl _,line_parity,q.guard.ends,q.guard.one,
    ?_,?_,fun R _ hr => Classical.choice (rescans R hr)⟩,rfl,rfl,rfl,rfl⟩
  · have eq (v : Bool) : (∑ C ∈ fam, if v ∈ C then duration p C else 0) = 3*p/8 := by
      unfold fam
      rw [sum_insert hu,sum_pair (by decide : ({false} : Finset Bool) ≠ {true})]
      cases v <;> simp only [mem_univ,mem_singleton,duration,ha,hb,ite_true,ite_false,
        Bool.false_eq_true,Bool.true_eq_false,add_zero,zero_add]
    exact fun a b => (eq a).trans (eq b).symm
  · intro S _
    unfold duration
    split <;> positivity
  · intro S hs
    rcases mem_insert.mp hs with rfl|hs
    · simp only [Fintype.sum_bool,pay,Ne.symm hb,mem_univ]
      simp
    rcases mem_insert.mp hs with rfl|hs
    · simp [pay]
    rw [mem_singleton.mp hs]
    simp only [Fintype.sum_bool,pay,duration,hb]
    simp
  · intro S _ v
    unfold pay
    split <;> positivity
  · intro S _ v h
    unfold pay at h
    split at h
    · next he => simp [he.1,he.2]
    · exact (lt_irrefl _ h).elim
  · intro v
    cases v
    · simp [pay,budget,prize]
    · exact (simultaneous p).1.le
  · intro v hv; exact (hv (mem_univ _)).elim
  · intro S _ v hv; exact (hv (mem_univ _)).elim
  · intro S hs hr
    exact q.guard.zero S hs (fun h => disjoint_left.mp h hr (mem_singleton_self _))
  · intro S _ hi; exact (lt_irrefl _ hi).elim

theorem prize_nonneg {p : ℚ} (hp : 0 < p) (v : Bool) : 0 ≤ prize p v := by
  cases v <;> simp [prize,hp.le]

/-- At the simultaneous event the first scan includes the edge, the
correction includes it once more, and the walk attains the upper bound. -/
theorem tight_run {p : ℚ} (hp : 0 < p) :
    ∃ a : Run line false (travel p) (prize p) (budget p),
      a.tree.grow = duration p ∧ a.tree.elapsed = duration p ∧ a.tree.pay = pay p ∧
      a.B = {()} ∧ a.K = univ ∧ a.J = {()} ∧ a.output () = 2 ∧
      Walk line false false a.W a.output ∧
      value (travel p) (prize p) a.W a.output = 3/2 * p := by
  obtain ⟨tr,_,hg,he,hpay⟩ := trace hp
  obtain ⟨d⟩ := Growth.exists_finished line univ false (travel p)
    (fun v => prize p v / 4) connected ⟨false,mem_univ _⟩
    (by intro e; unfold travel; positivity)
    (fun v => div_nonneg (prize_nonneg hp v) (by norm_num))
  obtain ⟨a,hB,hK,hT,hg',he',hpay'⟩ := complete_from_tree tr (π := prize p) d
  have hj : a.J = {()} := by
    have h := a.best.1 {true}
    rw [cut_true,hT,univ_inter,card_singleton] at h
    by_cases hm : () ∈ a.J
    · ext u
      cases u
      simp [hm]
    · simp [hm] at h
  have hn : 2 ≤ a.output () := by
    simp [Run.output,mult,hB,hj]
  have hw : a.W = univ := by
    have h := a.tour.supp () (by omega)
    apply eq_univ_of_forall
    intro v
    cases v
    · exact h.1
    · exact h.2
  have hv : value (travel p) (prize p) a.W a.output = 3*p/4 * (a.output () : ℚ) := by
    simp [value,cost,counts,travel,hw,Fintype.sum_bool]
  have hb := against_walk a (domination line a.T) (prize_nonneg hp) (Walk.stay false)
  erw [stay_cost,hv] at hb
  have ho : a.output () = 2 := by
    by_contra h
    have h' : (3 : ℚ) ≤ a.output () := by exact_mod_cast (show 3 ≤ a.output () by omega)
    linarith only [mul_le_mul_of_nonneg_left h' hp.le,hb,hp]
  refine ⟨a,hg'.trans hg,he'.trans he,hpay'.trans hpay,hB,hK,hj,ho,a.walk,?_⟩
  rw [hv,ho]
  norm_num
  ring

/-- Up to the given time neither a new tight edge nor an exhausted
nonroot payer exists. At that time both events occur. -/
theorem first_event {p : ℚ} (hp : 0 < p) :
    0 < duration p {true} ∧
    duration p {true} = budget p true ∧
    duration p {true} + duration p {false} = travel p () ∧
    (∀ t : ℚ, 0 ≤ t → t < duration p {true} → t < budget p true ∧ t+t < travel p ()) := by
  have ha : ({false} : Finset Bool) ≠ univ := by decide
  have hb : ({true} : Finset Bool) ≠ univ := by decide
  simp only [duration,ha,hb,ite_false,budget,prize,ite_true,travel]
  refine ⟨by positivity,trivial,by ring,?_⟩
  intro t _ ht
  exact ⟨ht,by linarith⟩

private def forest : Growth.Forest line {false} where
  P := {univ}
  Dof := fun _ => {()}
  famOf := fun _ => fam
  hist := by intro A h; rw [mem_singleton.mp h]; exact single_history
  nonempty := by intro A h; rw [mem_singleton.mp h]; exact ⟨true,mem_univ _⟩
  cover := fun v => ⟨univ,mem_singleton_self _,mem_univ v⟩
  unique := fun _ ha _ hb _ _ _ => (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
  base := ⟨univ,mem_singleton_self _,subset_univ _⟩

/-- A completed first-growth certificate with exactly the same history,
time and debits as the first trace of the tight example. -/
theorem finished {p : ℚ} (hp : 0 < p) :
    ∃ d : Growth.Finished line {false} true (travel p) (budget p),
      d.f.D = {()} ∧ d.f.fam = fam ∧ d.grow = duration p ∧
      d.elapsed = duration p ∧ d.pay = pay p ∧ ∀ S, ¬ d.inactiveSet S := by
  have hD : forest.D = {()} := by simp [Growth.Forest.D,forest]
  have hF : forest.fam = fam := by simp [Growth.Forest.fam,forest]
  obtain ⟨tr,htr,hg,he,hpay⟩ := trace hp
  refine ⟨⟨forest,duration p,duration p,pay p,?_,?_,fun _ _ => le_rfl,
    ?_,?_,?_,?_,?_,?_,by simp,?_,?_,fun _ => rfl⟩,
    hD,hF,rfl,rfl,rfl,?_⟩
  · rw [hF,← htr,← he]; exact tr.equal
  · rw [hF,← htr,← hg]; exact tr.nonneg
  · rw [hF,← htr,← hg]; exact tr.load
  · rw [hD,hF,← htr,← hg]; exact tr.tight
  · rw [hF,← htr,← hpay,← hg]
    intro S hs
    rw [tr.paid S hs]
    by_cases h : false ∈ S <;> simp [h]
  · rw [hF,← htr,← hpay]; exact tr.positive
  · rw [hF,← htr,← hpay]; exact tr.member
  · rw [hF,← htr,← hpay]; exact tr.budget
  · intro S _ hs; exact (lt_irrefl _ hs).elim
  · intro S hs hd
    have hu : S = univ := mem_singleton.mp hs
    subst S
    exact (disjoint_left.mp hd (mem_univ false) (mem_singleton_self false)).elim
  · intro S h
    exact (lt_irrefl _ h.2).elim

end PCTSP.Tightness
