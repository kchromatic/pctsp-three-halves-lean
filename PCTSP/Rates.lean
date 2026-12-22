module

public import PCTSP.Accounting

@[expose] public section

/-!
The constant rates between two successive events. Each active nonbase
component has one payer; any choice among its unexhausted vertices works.
-/
namespace PCTSP.Growth
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
    {s : Run g Q flag c β}

structure Rates (s : Run g Q flag c β) where
  q : Profile Q flag
  binaryTime : ∀ C, q.elapsed C = 0 ∨ q.elapsed C = 1
  binaryGrow : ∀ C, q.grow C = 0 ∨ q.grow C = 1
  binaryPay : ∀ C v, q.pay C v = 0 ∨ q.pay C v = 1
  support : ∀ C, C ∉ s.f.P → q.elapsed C = 0
  base : flag = true → ∀ C ∈ s.f.P, ¬Disjoint C Q → 0 < q.grow C
  live : ∀ C ∈ s.f.P, Disjoint C Q → ∀ v ∈ C, s.p.spent v < β v → 0 < q.grow C
  frozen : ∀ C, q.grow C < q.elapsed C → Disjoint C Q → Exhaust s.p β C
  save : ∀ v, s.p.spent v = β v → ∀ S, q.pay S v = 0

theorem rates (s : Run g Q flag c β) : Nonempty (Rates s) := by
  classical
  let debit (C : Finset V) := C ∈ s.f.P ∧ Disjoint C Q ∧ ∃ v ∈ C, s.p.spent v < β v
  let act (C : Finset V) := debit C ∨ (C ∈ s.f.P ∧ ¬Disjoint C Q ∧ flag = true)
  let time (C : Finset V) : ℚ := if C ∈ s.f.P then 1 else 0
  let grow (C : Finset V) : ℚ := if act C then 1 else 0
  let pay (C : Finset V) (v : V) : ℚ :=
    if h : debit C then if v = Classical.choose h.2.2 then 1 else 0 else 0
  have ha (C) (h : act C) : C ∈ s.f.P := h.elim And.left And.left
  have ht (v : V) : (∑ C : Finset V, if v ∈ C then time C else 0) = 1 := by
    obtain ⟨A,hA,hv⟩ := s.f.cover v
    rw [sum_eq_single A]
    · simp [hv,time,hA]
    · intro B _ hn
      by_cases hB : B ∈ s.f.P
      · have hb : v ∉ B := fun h => hn (s.f.unique _ hB _ hA v h hv)
        simp [hb]
      simp [time,hB]
    · simp
  have hshort (C) : grow C ≤ time C := by
    by_cases h : act C
    · simp [grow,h,time,ha C h]
    simp [grow,h,time]
    split <;> norm_num
  have hpaid (C) : (∑ v, pay C v) = if Disjoint C Q then grow C else 0 := by
    by_cases h : debit C
    · simp [pay,h,h.2.1,grow,show act C from Or.inl h]
    by_cases hd : Disjoint C Q
    · have hnot : ¬act C := fun a => a.elim h fun k => k.2.1 hd
      simp [pay,h,hd,grow,hnot]
    simp [pay,h,hd]
  have hpos (C v) : 0 ≤ pay C v := by
    unfold pay
    split_ifs <;> norm_num
  have hs (C v) (hp : pay C v ≠ 0) : v ∈ C ∧ s.p.spent v < β v := by
    by_cases h : debit C
    · have he : v = Classical.choose h.2.2 := by
        by_contra hn
        simp [pay,h,hn] at hp
      rw [he]
      exact Classical.choose_spec h.2.2
    simp [pay,h] at hp
  have hin (hf : flag = false) (C) (h : ¬Disjoint C Q) : grow C = 0 := by
    have hn : ¬ act C := fun a =>
      a.elim (fun d => h d.2.1) fun k => Bool.false_ne_true (hf.symm.trans k.2.2)
    exact ite_eq_right hn
  let q : Profile Q flag := ⟨time,grow,pay,fun u v => (ht u).trans (ht v).symm,
    fun C => by unfold grow; split <;> norm_num, hshort,hpaid,hpos,
    fun C v h => Classical.byContradiction fun hn => h (hs C v hn).1,hin⟩
  have active (C) (h : act C) : 0 < q.grow C := by simp [q,grow,h]
  have live (C) (hc : C ∈ s.f.P) (hd : Disjoint C Q) (v) (hv : v ∈ C)
      (hl : s.p.spent v < β v) : 0 < q.grow C :=
    active C (.inl ⟨hc,hd,v,hv,hl⟩)
  have bt (C) : q.elapsed C = 0 ∨ q.elapsed C = 1 := by
    change time C = 0 ∨ time C = 1
    unfold time
    split <;> simp
  have bg (C) : q.grow C = 0 ∨ q.grow C = 1 := by
    change grow C = 0 ∨ grow C = 1
    unfold grow
    split <;> simp
  have bp (C v) : q.pay C v = 0 ∨ q.pay C v = 1 := by
    change pay C v = 0 ∨ pay C v = 1
    unfold pay
    split_ifs <;> simp
  refine ⟨⟨q,bt,bg,bp,fun C hn => ite_eq_right hn,fun hf C hc hd => active C (.inr ⟨hc,hd,hf⟩),
    live, ?_, ?_⟩⟩
  · intro C h hd
    have hn : C ∈ s.f.P := by
      by_contra hn
      have hh : q.elapsed C = 0 := ite_eq_right hn
      exact not_lt_of_ge (q.nonneg C) (h.trans_eq hh)
    refine s.exhaust hn fun v hv => (s.budget v).eq_or_lt.elim id fun hl => ?_
    have he : q.grow C = 1 := ite_eq_left (show act C from .inl ⟨hn,hd,v,hv,hl⟩)
    have ht' : q.elapsed C = 1 := ite_eq_left hn
    exact (h.ne (he.trans ht'.symm)).elim
  · intro v h S
    by_contra hn
    exact (hs S v hn).2.ne h

namespace Rates
variable (d : Rates s)

theorem cross {e : E} (h : 0 < d.q.load g e) : ∃ A ∈ s.f.P, e ∈ g.cut A := by
  by_contra hn
  refine h.ne' (sum_eq_zero fun C _ => ?_)
  by_cases he : e ∈ g.cut C
  · have hc : C ∉ s.f.P := fun hh => hn ⟨C,hh,he⟩
    exact (ite_eq_left he).trans (d.q.no_time C (d.support C hc))
  exact ite_eq_right he

theorem zero_old (e : E) (he : e ∈ s.f.D) : d.q.load g e = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (d.q.load_nonneg _ _)
  obtain ⟨A,ha,hc⟩ := d.cross h
  exact s.f.no_old ha he hc

theorem preserve (t : ℚ) (ht : 0 ≤ t) (C : Finset V) (hc : Exhaust s.p β C) :
    Exhaust (s.p.add d.q t ht) β C := by
  intro v hv
  obtain ⟨h,hh⟩ := hc v hv
  refine ⟨?_,fun S hn => hh S ?_⟩
  · have hz : d.q.spent v = 0 := sum_eq_zero fun A _ => d.save v h A
    rw [Profile.spent_add,h,hz,mul_zero,add_zero]
  · simpa only [Profile.add,d.save v h S,mul_zero,add_zero] using hn

def advance (t : ℚ) (ht : 0 ≤ t)
    (b : ∀ v, s.p.spent v + t * d.q.spent v ≤ β v)
    (l : ∀ e, s.p.load g e + t * d.q.load g e ≤ c e) : Run g Q flag c β where
  f := s.f
  p := s.p.add d.q t ht
  support := by
    intro C hc
    have hn : C ∉ s.f.P := fun h => hc (s.f.top h)
    simp [Profile.add, s.support C hc, d.support C hn]
  budget := fun v => (Profile.spent_add _ _ _ _ v).le.trans (b v)
  load := fun e => (Profile.load_add _ _ _ _ _ e).le.trans (l e)
  tight := by
    intro e he
    rw [Profile.load_add,d.zero_old e he,mul_zero,add_zero,s.tight e he]
  frozen := by
    intro C h hd
    refine d.preserve t ht C ?_
    by_cases hs : s.p.grow C < s.p.elapsed C
    · exact s.frozen C hs hd
    apply d.frozen C _ hd
    by_contra hq
    exact not_lt_of_ge (add_le_add (le_of_not_gt hs)
      (mul_le_mul_of_nonneg_left (le_of_not_gt hq) ht)) h

end Rates
end PCTSP.Growth
