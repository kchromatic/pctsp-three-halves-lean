module

public import PCTSP.Rates
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
Event-driven existence of a first or second growth, §3.1.
At each event either two current components merge or an additional
vertex exhausts its budget. The stop conditions are proved from the
absence of positive resource rates. The induction parameter gives
the event bound directly; no limiting argument is used.
-/

namespace PCTSP.Growth
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
    {s : Run g Q flag c β}

/-- Advance by the least slack/rate over the moving resources. -/
theorem event {A : Type} [Fintype A] (used rate lim : A → ℚ)
    (hu : ∀ i, used i ≤ lim i) (h : ∃ i, 0 < rate i) :
    ∃ t : ℚ, 0 ≤ t ∧ (∀ i, used i + t * rate i ≤ lim i) ∧
      ∃ i, 0 < rate i ∧ used i + t * rate i = lim i := by
  let J := univ.filter fun i => 0 < rate i
  obtain ⟨i,hi⟩ := h
  have hn : J.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  let r (i : A) := (lim i - used i) / rate i
  obtain ⟨j,hj,hmin⟩ := exists_min_image J r hn
  have hpos := (mem_filter.mp hj).2
  have ht : 0 ≤ r j := div_nonneg (sub_nonneg.mpr (hu j)) hpos.le
  refine ⟨r j,ht,fun k => ?_,j,hpos,?_⟩
  · by_cases hk : 0 < rate k
    · have h' := (le_div_iff₀ hk).mp (hmin k (mem_filter.mpr ⟨mem_univ k,hk⟩))
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hk)
    linarith [hu k]
  · unfold r
    rw [div_mul_cancel₀ _ hpos.ne']
    ring

namespace Run

def remaining (s : Run g Q flag c β) := univ.filter fun v => s.p.spent v < β v

def potential (s : Run g Q flag c β) : ℕ := s.f.P.card + s.remaining.card

theorem merge_step (s : Run g Q flag c β) {e : E}
    (cross : ∃ A ∈ s.f.P, e ∈ g.cut A) (tight : c e = s.p.load g e) :
    ∃ z : Run g Q flag c β, z.potential < s.potential ∧ z.p = s.p := by
  obtain ⟨z,hcard,hp⟩ := s.merge cross tight
  have he : z.remaining = s.remaining := by simp [remaining,hp]
  refine ⟨z,?_,hp⟩
  rw [potential, potential, he]
  exact Nat.add_lt_add_right hcard s.remaining.card
end Run

namespace Rates
variable (d : Rates s)

def moving (d : Rates s) : Prop :=
  (∃ v, 0 < d.q.spent v) ∨ (∃ e, 0 < d.q.load g e)

theorem advance_step (move : d.moving) :
    ∃ z : Run g Q flag c β, z.potential < s.potential ∧
      ∃ (t : ℚ) (ht : 0 ≤ t), z.p = s.p.add d.q t ht ∧
        ((∃ v, 0 < d.q.spent v ∧ s.p.spent v + t * d.q.spent v = β v) ∨
         (∃ e, 0 < d.q.load g e ∧ s.p.load g e + t * d.q.load g e = c e)) := by
  let u := Sum.elim s.p.spent (s.p.load g)
  let r := Sum.elim d.q.spent (d.q.load g)
  let m := Sum.elim β c
  have hu : ∀ i, u i ≤ m i := by
    rintro (v|e)
    · exact s.budget v
    exact s.load e
  have hr : ∃ i, 0 < r i := by
    rcases move with ⟨v,hv⟩|⟨e,he⟩
    · exact ⟨.inl v,hv⟩
    exact ⟨.inr e,he⟩
  obtain ⟨t,ht,hle,i,hi,heq⟩ := event u r m hu hr
  let a := d.advance t ht (fun v => hle (.inl v)) (fun e => hle (.inr e))
  have sub : a.remaining ⊆ s.remaining := by
    intro v hv
    have h : (s.p.add d.q t ht).spent v < β v := (mem_filter.mp hv).2
    rw [Profile.spent_add] at h
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg ht (d.q.spent_nonneg v))) h⟩
  cases i with
  | inl v =>
    change 0 < d.q.spent v at hi
    change s.p.spent v + t * d.q.spent v = β v at heq
    have hv : v ∈ s.remaining := by
      refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (s.budget v) fun h => ?_⟩
      exact hi.ne' (sum_eq_zero fun C _ => d.save v h C)
    have hn : v ∉ a.remaining := by
      intro h
      have hh : (s.p.add d.q t ht).spent v < β v := (mem_filter.mp h).2
      rw [Profile.spent_add,heq] at hh
      exact (lt_irrefl _ hh)
    exact ⟨a,Nat.add_lt_add_left (card_lt_card ⟨sub,fun h => hn (h hv)⟩) s.f.P.card,
      t,ht,rfl,.inl ⟨v,hi,heq⟩⟩
  | inr e =>
    change 0 < d.q.load g e at hi
    change s.p.load g e + t * d.q.load g e = c e at heq
    have htight : c e = a.p.load g e :=
      heq.symm.trans (Profile.load_add _ _ _ _ ht e).symm
    obtain ⟨z,hz,hp⟩ := a.merge_step (d.cross hi) htight
    exact ⟨z,hz.trans_le (Nat.add_le_add_left (card_le_card sub) s.f.P.card),
      t,ht,hp,.inr ⟨e,hi,heq⟩⟩

theorem stationary (stop : ¬d.moving)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) : ∃ z : Finished g Q flag c β,
      z.elapsed = s.p.elapsed ∧ z.grow = s.p.grow ∧ z.pay = s.p.pay ∧ z.f = s.f := by
  refine ⟨s.finish ?_ ?_,rfl,rfl,rfl,rfl⟩
  · intro C hc hd
    refine s.exhaust hc fun v hv => (s.budget v).eq_or_lt.elim id fun hl => ?_
    exact (stop (.inl (d.q.payer _ (d.live C hc hd v hv hl) hd))).elim
  · intro hf
    obtain ⟨C,hc,hsub⟩ := s.f.base
    obtain ⟨v,hv⟩ := base
    have hit : ¬Disjoint C Q := fun h => disjoint_left.mp h (hsub hv) hv
    have hall : C = univ := by
      by_contra hn
      obtain ⟨e,he⟩ := conn C (s.f.nonempty C hc) hn
      exact stop (.inr ⟨e,d.q.load_pos g he (d.base hf C hc hit)⟩)
    subst C
    ext A
    constructor
    · intro ha
      obtain ⟨u,hu⟩ := s.f.nonempty _ ha
      exact mem_singleton.mpr (s.f.unique _ ha _ hc u hu (mem_univ u))
    intro ha
    rwa [mem_singleton.mp ha]

end Rates

/-- Process zero-time mergers first, including ties. -/
theorem complete (s : Run g Q flag c β)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) : Nonempty (Finished g Q flag c β) := by
  by_cases tight : ∃ e, (∃ A ∈ s.f.P, e ∈ g.cut A) ∧ c e = s.p.load g e
  · obtain ⟨e,he,ht⟩ := tight
    obtain ⟨z,hz,_⟩ := s.merge_step he ht
    exact complete z conn base
  obtain ⟨d⟩ := rates s
  by_cases move : d.moving
  · obtain ⟨z,hz,_⟩ := d.advance_step move
    exact complete z conn base
  obtain ⟨z,_⟩ := d.stationary move conn base
  exact ⟨z⟩
termination_by s.potential
decreasing_by all_goals exact hz

theorem exists_finished (g : Graph V E) (Q : Finset V) (flag : Bool)
    (c : E → ℚ) (β : V → ℚ)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (hc : ∀ e, 0 ≤ c e) (hb : ∀ v, 0 ≤ β v) :
    Nonempty (Finished g Q flag c β) := by
  obtain ⟨s⟩ := Run.initial g Q flag c β base hc hb
  exact complete s conn base

end PCTSP.Growth
