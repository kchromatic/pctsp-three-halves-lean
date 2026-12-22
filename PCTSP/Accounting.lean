module

public import PCTSP.Finished
public import PCTSP.Merge

@[expose] public section

/-! Accounting invariants for a growth stopped at any event. Sums indexed
by all subsets make this accounting invariant under a zero-time merger.
The fields vanish away from the actual merger history. -/

namespace PCTSP.Growth
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] {Q : Finset V} {flag : Bool}

structure Profile (Q : Finset V) (flag : Bool) where
  elapsed : Finset V → ℚ
  grow : Finset V → ℚ
  pay : Finset V → V → ℚ
  equal : ∀ u v : V, (∑ C : Finset V, if u ∈ C then elapsed C else 0) =
      ∑ C : Finset V, if v ∈ C then elapsed C else 0
  nonneg : ∀ C, 0 ≤ grow C
  short : ∀ C, grow C ≤ elapsed C
  paid : ∀ C, (∑ v, pay C v) = if Disjoint C Q then grow C else 0
  positive : ∀ C v, 0 ≤ pay C v
  outside : ∀ C v, v ∉ C → pay C v = 0
  inactive : flag = false → ∀ C, ¬Disjoint C Q → grow C = 0

namespace Profile
variable (p q : Profile Q flag)

def empty (Q : Finset V) (flag : Bool) : Profile Q flag :=
  ⟨fun _ => 0, fun _ => 0, fun _ _ => 0, by simp, fun _ => le_rfl, fun _ => le_rfl,
    by simp, fun _ _ => le_rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def add (t : ℚ) (ht : 0 ≤ t) : Profile Q flag where
  elapsed := fun C => p.elapsed C + t * q.elapsed C
  grow := fun C => p.grow C + t * q.grow C
  pay := fun C v => p.pay C v + t * q.pay C v
  equal := by
    intro u v
    have split (a : V) : (∑ C : Finset V, if a ∈ C then p.elapsed C + t * q.elapsed C else 0) =
        (∑ C : Finset V, if a ∈ C then p.elapsed C else 0) +
        t * (∑ C : Finset V, if a ∈ C then q.elapsed C else 0) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun C _ => by by_cases h : a ∈ C <;> simp [h]
    rw [split, split, p.equal u v, q.equal u v]
  nonneg := fun C => add_nonneg (p.nonneg C) (mul_nonneg ht (q.nonneg C))
  short := fun C => add_le_add (p.short C) (mul_le_mul_of_nonneg_left (q.short C) ht)
  paid := by
    intro C
    rw [sum_add_distrib, ← mul_sum, p.paid C, q.paid C]
    by_cases h : Disjoint C Q <;> simp [h]
  positive := fun C v => add_nonneg (p.positive C v) (mul_nonneg ht (q.positive C v))
  outside := by
    intro C v h
    simp [p.outside C v h, q.outside C v h]
  inactive := by
    intro h C hn
    simp [p.inactive h C hn, q.inactive h C hn]

def spent (v : V) : ℚ := ∑ C, p.pay C v

theorem spent_add (t : ℚ) (ht : 0 ≤ t) (v : V) :
    (p.add q t ht).spent v = p.spent v + t * q.spent v := by
  simp only [spent, add, sum_add_distrib, mul_sum]

theorem spent_nonneg (v : V) : 0 ≤ p.spent v := sum_nonneg fun C _ => p.positive C v

theorem no_pay (C : Finset V) (h : p.grow C = 0) (v : V) : p.pay C v = 0 := by
  have hh := single_le_sum (f := p.pay C) (fun u _ => p.positive C u) (mem_univ v)
  rw [p.paid C, h, ite_self] at hh
  exact le_antisymm hh (p.positive C v)

theorem no_time (C : Finset V) (h : p.elapsed C = 0) : p.grow C = 0 :=
  le_antisymm ((p.short C).trans h.le) (p.nonneg C)

theorem localPay {C : Finset V} {v : V} (h : p.pay C v ≠ 0) : v ∈ C :=
  Classical.byContradiction fun hn => h (p.outside C v hn)

theorem payer (C : Finset V) (h : 0 < p.grow C) (hd : Disjoint C Q) :
    ∃ v, 0 < p.spent v := by
  by_contra hn
  have hz : (∑ v, p.pay C v) = 0 := by
    apply sum_eq_zero
    intro v _
    have hv : p.pay C v ≤ p.spent v :=
      single_le_sum (f := fun S => p.pay S v) (fun S _ => p.positive S v) (mem_univ C)
    exact le_antisymm (hv.trans (le_of_not_gt fun h => hn ⟨v,h⟩)) (p.positive C v)
  rw [p.paid C, ite_eq_left hd] at hz
  exact ne_of_gt h hz

variable [Fintype E] [DecidableEq E] (g : Graph V E)
def load (e : E) : ℚ := ∑ C : Finset V, if e ∈ g.cut C then p.grow C else 0

theorem load_add (t : ℚ) (ht : 0 ≤ t) (e : E) :
    (p.add q t ht).load g e = p.load g e + t * q.load g e := by
  unfold load
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun C _ => by by_cases h : e ∈ g.cut C <;> simp [h, add]

theorem load_nonneg (e : E) : 0 ≤ p.load g e :=
  sum_nonneg fun C _ => by split <;> [exact p.nonneg C; exact le_rfl]

theorem load_pos {e : E} {C : Finset V} (he : e ∈ g.cut C) (h : 0 < p.grow C) :
    0 < p.load g e := by
  have h1 : (if e ∈ g.cut C then p.grow C else 0) ≤ p.load g e :=
    single_le_sum (f := fun A => if e ∈ g.cut A then p.grow A else 0)
      (fun A _ => by by_cases hA : e ∈ g.cut A <;> simp [hA,p.nonneg A]) (mem_univ C)
  rw [ite_eq_left he] at h1
  exact h.trans_le h1
end Profile

variable [DecidableEq E] [Fintype E] {g : Graph V E} {c : E → ℚ} {β : V → ℚ}

/-- A frozen component has used up all budgets, before any subsequent
merger. This stronger property also identifies the components paid by v. -/
def Exhaust (p : Profile Q flag) (β : V → ℚ) (C : Finset V) : Prop :=
  ∀ v ∈ C, p.spent v = β v ∧ (∀ S, p.pay S v ≠ 0 → S ⊆ C)

structure Run (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ) where
  f : Forest g Q
  p : Profile Q flag
  support : ∀ C, C ∉ f.fam → p.elapsed C = 0
  budget : ∀ v, p.spent v ≤ β v
  load : ∀ e, p.load g e ≤ c e
  tight : ∀ e ∈ f.D, c e = p.load g e
  frozen : ∀ C, p.grow C < p.elapsed C → Disjoint C Q → Exhaust p β C

namespace Run
variable (s : Run g Q flag c β)

theorem initial (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ)
    (base : Q.Nonempty) (hc : ∀ e, 0 ≤ c e) (hb : ∀ v, 0 ≤ β v) :
    Nonempty (Run g Q flag c β) := by
  obtain ⟨f,h⟩ := Forest.initial g Q base
  exact ⟨⟨f, Profile.empty Q flag, fun _ _ => rfl, by simpa [Profile.empty, Profile.spent] using hb,
    by simpa [Profile.empty, Profile.load] using hc, by simp [h],
    fun _ hl => (lt_irrefl _ hl).elim⟩⟩

theorem merge {e : E} (cross : ∃ A ∈ s.f.P, e ∈ g.cut A) (tight : c e = s.p.load g e) :
    ∃ z : Run g Q flag c β, z.f.P.card < s.f.P.card ∧ z.p = s.p := by
  obtain ⟨f,hcard,hfam,hD⟩ := s.f.merge cross
  have ht (i) (hi : i ∈ f.D) : c i = s.p.load g i := by
    rcases mem_insert.mp (hD hi) with rfl|h
    · exact tight
    exact s.tight i h
  exact ⟨⟨f,s.p,fun C h => s.support C fun hh => h (hfam hh),
    s.budget,s.load,ht,s.frozen⟩,hcard,rfl⟩

theorem spent_fam (v : V) : (∑ C ∈ s.f.fam, s.p.pay C v) = s.p.spent v := by
  exact sum_subset (subset_univ _) fun C _ hn => s.p.no_pay C (s.p.no_time C (s.support C hn)) v

theorem load_fam (e : E) :
    (∑ C ∈ s.f.fam, if e ∈ g.cut C then s.p.grow C else 0) = s.p.load g e := by
  exact sum_subset (subset_univ _) fun C _ hn => by simp [s.p.no_time C (s.support C hn)]

theorem exhaust {C : Finset V} (hC : C ∈ s.f.P) (h : ∀ v ∈ C, s.p.spent v = β v) :
    Exhaust s.p β C := by
  refine fun v hv => ⟨h v hv, fun S hs => ?_⟩
  have hS : S ∈ s.f.fam := by
    by_contra hn
    exact hs (s.p.no_pay S (s.p.no_time S (s.support S hn)) v)
  exact s.f.nested hS hC (s.p.localPay hs) hv

def finish (final : ∀ C ∈ s.f.P, Disjoint C Q → Exhaust s.p β C)
    (spanning : flag = true → s.f.P = {univ}) : Finished g Q flag c β where
  f := s.f
  elapsed := s.p.elapsed
  grow := s.p.grow
  pay := s.p.pay
  equal := by
    intro u v
    have h (w : V) : (∑ C ∈ s.f.fam, if w ∈ C then s.p.elapsed C else 0) =
        ∑ C : Finset V, if w ∈ C then s.p.elapsed C else 0 :=
      sum_subset (subset_univ _) fun C _ hn => by simp [s.support C hn]
    rw [h, h, s.p.equal u v]
  nonneg := fun C _ => s.p.nonneg C
  short := fun C _ => s.p.short C
  load := fun e => (s.load_fam e).le.trans (s.load e)
  tight := fun e he => (s.tight e he).trans (s.load_fam e).symm
  paid := fun C _ => s.p.paid C
  positive := fun C _ => s.p.positive C
  member := fun _ _ _ h => s.p.localPay h.ne'
  budget := fun v => (s.spent_fam v).le.trans (s.budget v)
  inactive := fun h C _ hp => Classical.byContradiction fun hn => hp.ne' (s.p.inactive h C hn)
  frozen := fun C _ hs hd v hv =>
    ⟨(s.spent_fam v).trans (s.frozen C hs hd v hv).1,fun S _ => (s.frozen C hs hd v hv).2 S⟩
  final := fun C hc hd v hv =>
    ⟨(s.spent_fam v).trans (final C hc hd v hv).1,fun S _ => (final C hc hd v hv).2 S⟩
  spanning := spanning

end Run
end PCTSP.Growth
