module

public import PCTSP.Grid

@[expose] public section

/-!
Quantitative accounting for §3.1. A trail records the potential drop and
the accounting update at each event. This representation deliberately
retains no data about the order used to break ties. At every prefix of
length i, a common input denominator D can be replaced by D·2^i. With
input magnitudes at most M, all accumulated component, payment and
resource quantities have nonnegative numerators at most (i+1)M D·2^i.
-/
namespace PCTSP.Growth
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}

structure Scale (c : E → ℚ) (β : V → ℚ) (D M : ℕ) : Prop where
  pos : 0 < D
  cost : ∀ e, Grid D (c e)
  budget : ∀ v, Grid D (β v)
  costBound : ∀ e, c e ≤ M
  budgetBound : ∀ v, β v ≤ M

inductive Trail : ℕ → Run g Q flag c β → Prop
  | start (s : Run g Q flag c β) (empty : s.p = Profile.empty Q flag) : Trail 0 s
  | merge {i : ℕ} {s z : Run g Q flag c β} (before : Trail i s)
      (dec : z.potential < s.potential) (same : z.p = s.p)
      (edge : ∃ e, (∃ A ∈ s.f.P, e ∈ g.cut A) ∧ c e = s.p.load g e) : Trail (i+1) z
  | advance {i : ℕ} {s z : Run g Q flag c β} (before : Trail i s)
      (dec : z.potential < s.potential) (d : Rates s) (t : ℚ) (ht : 0 ≤ t)
      (update : z.p = s.p.add d.q t ht)
      (hit : (∃ v, 0 < d.q.spent v ∧ s.p.spent v + t * d.q.spent v = β v) ∨
         (∃ e, 0 < d.q.load g e ∧ s.p.load g e + t * d.q.load g e = c e)) :
      Trail (i+1) z

variable {i D M : ℕ} {s : Run g Q flag c β}

theorem Trail.count (p : Trail i s) : i + s.potential ≤ 2 * Fintype.card V := by
  induction p with
  | start a _ => simpa using a.count
  | merge _ _ _ _ ih => omega
  | advance _ _ _ _ _ _ _ ih => omega

theorem Trail.represented (p : Trail i s) (sc : Scale c β D M) :
    Represented s.p (D * 2^i) (i * (M:ℚ)) ∧ Scale c β (D * 2^i) M := by
  have dbl {L : ℕ} (a : Scale c β L M) : Scale c β (L*2) M :=
    ⟨Nat.mul_pos a.pos (by decide),fun e => (a.cost e).double,fun v => (a.budget v).double,
      a.costBound,a.budgetBound⟩
  induction p with
  | start a h =>
    simp only [h,pow_zero,mul_one,Nat.cast_zero,zero_mul]
    exact ⟨Represented.empty,sc⟩
  | @merge j a z _ _ h _ ih =>
    rw [h,pow_succ,← mul_assoc D,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ⟨ih.1.double (Nat.cast_nonneg M),dbl ih.2⟩
  | @advance j a z _ _ d t ht h hit ih =>
    have step : Grid (D * 2^j * 2) t ∧ t ≤ M := by
      rcases hit with ⟨v,hv,heq⟩|⟨e,he,heq⟩
      · have hv' : d.q.spent v = 1 := (d.speed_vertex v).resolve_left hv.ne'
        exact Grid.bind (ih.1.spent v) (ih.2.budget v) (a.p.spent_nonneg v)
          (sc.budgetBound v) ht heq (.inl hv')
      · exact Grid.bind (ih.1.load g e) (ih.2.cost e) (a.p.load_nonneg g e)
          (sc.costBound e) ht heq ((d.speed_edge e).resolve_left he.ne')
    rw [h,pow_succ,← mul_assoc D,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ⟨ih.1.update d ht step.1 step.2,dbl ih.2⟩

def Encoded (D N : ℕ) (x : ℚ) : Prop :=
  ∃ k : ℤ, 0 ≤ k ∧ k ≤ (N:ℤ)*D ∧ x * D = k

/-- All component and resource coordinates at any event. -/
theorem Trail.coordinates (p : Trail i s) (sc : Scale c β D M) :
    (∀ C, Encoded (D*2^i) ((i+1)*M) (s.p.elapsed C) ∧
          Encoded (D*2^i) ((i+1)*M) (s.p.grow C) ∧
          ∀ v, Encoded (D*2^i) ((i+1)*M) (s.p.pay C v)) ∧
    (∀ e, Encoded (D*2^i) ((i+1)*M) (s.p.load g e)) ∧
    ∀ v, Encoded (D*2^i) ((i+1)*M) (s.p.spent v) := by
  obtain ⟨a,_⟩ := p.represented sc
  have hM : (M : ℚ) ≤ ((i+1)*M : ℕ) := by
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) i) (Nat.cast_nonneg (α:=ℚ) M)]
  refine ⟨fun C => ?_,fun e => (a.load g e).encode (s.p.load_nonneg g e)
    ((s.load e).trans ((sc.costBound e).trans hM)),fun v => (a.spent v).encode
    (s.p.spent_nonneg v) ((s.budget v).trans ((sc.budgetBound v).trans hM))⟩
  have he : s.p.elapsed C ≤ ((i+1)*M : ℕ) := by
    push_cast
    linarith [a.bound C,Nat.cast_nonneg (α:=ℚ) M]
  have hg := (s.p.short C).trans he
  refine ⟨(a.elapsed C).encode ((s.p.nonneg C).trans (s.p.short C)) he,
    (a.grow C).encode (s.p.nonneg C) hg,fun v => (a.pay C v).encode (s.p.positive C v) ?_⟩
  have hp := single_le_sum (f := s.p.pay C) (fun u _ => s.p.positive C u) (mem_univ v)
  rw [s.p.paid C] at hp
  exact hp.trans (by split <;> [exact hg; exact Nat.cast_nonneg _])

def Trailed (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ) : Prop :=
  ∃ (i : ℕ) (z : Run g Q flag c β) (a : Finished g Q flag c β),
    Trail i z ∧ a.elapsed = z.p.elapsed ∧ a.grow = z.p.grow ∧ a.pay = z.p.pay ∧ a.f = z.f

theorem follow (s : Run g Q flag c β) (i : ℕ) (p : Trail i s)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) : Trailed g Q flag c β := by
  by_cases tight : ∃ e, (∃ A ∈ s.f.P, e ∈ g.cut A) ∧ c e = s.p.load g e
  · obtain ⟨e,he,ht⟩ := tight
    obtain ⟨z,hz,hp⟩ := s.merge_step he ht
    exact follow z (i+1) (.merge p hz hp ⟨e,he,ht⟩) conn base
  obtain ⟨d⟩ := rates s
  by_cases move : d.moving
  · obtain ⟨z,hz,t,ht,hp,hit⟩ := d.advance_step move
    exact follow z (i+1) (.advance p hz d t ht hp hit) conn base
  obtain ⟨a,ha⟩ := d.stationary move conn base
  exact ⟨i,s,a,p,ha⟩
termination_by s.potential
decreasing_by all_goals exact hz

theorem trail_exists (g : Graph V E) (Q : Finset V) (flag : Bool)
    (c : E → ℚ) (β : V → ℚ)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (hc : ∀ e, 0 ≤ c e) (hb : ∀ v, 0 ≤ β v) :
    Trailed g Q flag c β := by
  obtain ⟨f,h⟩ := Forest.initial g Q base
  let s : Run g Q flag c β := ⟨f, Profile.empty Q flag, fun _ _ => rfl,
    by simpa [Profile.empty, Profile.spent] using hb,
    by simpa [Profile.empty, Profile.load] using hc, by simp [h],
    fun _ hl => (lt_irrefl _ hl).elim⟩
  exact follow s 0 (.start s rfl) conn base

theorem bounded_growth (g : Graph V E) (Q : Finset V) (flag : Bool)
    (c : E → ℚ) (β : V → ℚ)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (hc : ∀ e, 0 ≤ c e) (hb : ∀ v, 0 ≤ β v)
    (sc : Scale c β D M) :
    ∃ (i : ℕ) (z : Run g Q flag c β) (a : Finished g Q flag c β),
      Trail i z ∧ i ≤ 2 * Fintype.card V ∧
      (∀ C, Encoded (D*2^i) ((i+1)*M) (a.elapsed C) ∧
            Encoded (D*2^i) ((i+1)*M) (a.grow C) ∧
            ∀ v, Encoded (D*2^i) ((i+1)*M) (a.pay C v)) ∧
      a.elapsed = z.p.elapsed ∧ a.grow = z.p.grow ∧ a.pay = z.p.pay ∧ a.f = z.f := by
  obtain ⟨i,z,a,p,h1,h2,h3,h4⟩ := trail_exists g Q flag c β conn base hc hb
  refine ⟨i,z,a,p,(Nat.le_add_right _ _).trans p.count,?_,h1,h2,h3,h4⟩
  rw [h1,h2,h3]
  exact (p.coordinates sc).1

end PCTSP.Growth
