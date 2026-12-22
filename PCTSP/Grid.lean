module

public import PCTSP.Speeds

@[expose] public section

/-! Common denominator and magnitude invariants for the growth. -/

namespace PCTSP.Growth
open Finset

def Grid (D : ℕ) (x : ℚ) : Prop := ∃ k : ℤ, x * D = k

namespace Grid
variable {x y t M : ℚ} {D : ℕ}

theorem zero : Grid D 0 := ⟨0,by simp⟩

theorem add (h : Grid D x) (g : Grid D y) : Grid D (x+y) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i+j,by rw [add_mul,hi,hj,Int.cast_add]⟩

theorem sub (h : Grid D x) (g : Grid D y) : Grid D (x-y) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i-j,by rw [sub_mul,hi,hj,Int.cast_sub]⟩

theorem sum {A : Type} (S : Finset A) (f : A → ℚ) (h : ∀ a, Grid D (f a)) :
    Grid D (∑ a ∈ S, f a) := by
  obtain ⟨k,hk⟩ := Classical.skolem.mp h
  exact ⟨∑ a ∈ S, k a,by simp only [sum_mul,hk,Int.cast_sum]⟩

theorem double (h : Grid D x) : Grid (D*2) x := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i*2,?_⟩
  rw [Nat.cast_mul,← mul_assoc,hi]
  push_cast
  rfl

theorem half (h : Grid D (2 * x)) : Grid (D*2) x := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  rw [← hi,Nat.cast_mul]
  push_cast
  ring

theorem update {r : ℚ} (h : Grid D x) (ht : Grid (D*2) t) (hr : r = 0 ∨ r = 1) :
    Grid (D*2) (x+t*r) := by
  rcases hr with rfl|rfl
  · simpa only [mul_zero,add_zero] using h.double
  simpa only [mul_one] using h.double.add ht

theorem bind {r : ℚ} (hx : Grid D x) (hy : Grid D y) (hn : 0 ≤ x)
    (hu : y ≤ M) (ht : 0 ≤ t) (he : x + t * r = y) (hr : r = 1 ∨ r = 2) :
    Grid (D*2) t ∧ t ≤ M := by
  rcases hr with rfl|rfl
  · exact ⟨(show Grid D t from (show y-x=t by linarith) ▸ hy.sub hx).double, by linarith⟩
  · exact ⟨(show Grid D (2*t) from (show y-x=2*t by linarith) ▸ hy.sub hx).half, by linarith⟩

theorem encode {N : ℕ} (h : Grid D x) (hl : 0 ≤ x) (hu : x ≤ N) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ (N:ℤ)*D ∧ x * D = k := by
  obtain ⟨k,hk⟩ := h
  have hn := mul_nonneg hl (Nat.cast_nonneg (α:=ℚ) D)
  have he := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℚ) D)
  rw [hk] at hn he
  exact ⟨k,by exact_mod_cast hn,by exact_mod_cast he,hk⟩
end Grid

variable {V E : Type} [DecidableEq V] [Fintype V] {Q : Finset V} {flag : Bool}
    {D : ℕ} {M : ℚ} {p q : Profile Q flag}

structure Represented (p : Profile Q flag) (D : ℕ) (M : ℚ) : Prop where
  elapsed : ∀ C, Grid D (p.elapsed C)
  grow : ∀ C, Grid D (p.grow C)
  pay : ∀ C v, Grid D (p.pay C v)
  bound : ∀ C, p.elapsed C ≤ M

namespace Represented

theorem empty : Represented (Profile.empty Q flag) D 0 :=
  ⟨fun _ => Grid.zero,fun _ => Grid.zero,fun _ _ => Grid.zero,fun _ => le_rfl⟩

theorem spent (h : Represented p D M) (v) : Grid D (p.spent v) :=
  Grid.sum _ _ fun C => h.pay C v

theorem load [DecidableEq E] [Fintype E] (h : Represented p D M)
    (g : Graph V E) (e) : Grid D (p.load g e) := by
  unfold Profile.load
  refine Grid.sum _ _ fun C => ?_
  by_cases hc : e ∈ g.cut C
  · rw [ite_eq_left hc]
    exact h.grow C
  rw [ite_eq_right hc]
  exact Grid.zero

theorem double {N : ℚ} (h : Represented p D M) (hn : 0 ≤ N) :
    Represented p (D*2) (M + N) :=
  ⟨fun C => (h.elapsed C).double,fun C => (h.grow C).double,fun C v => (h.pay C v).double,
    fun C => (h.bound C).trans (le_add_of_nonneg_right hn)⟩

variable [DecidableEq E] [Fintype E] {g : Graph V E} {c : E → ℚ} {β : V → ℚ}
    {s : Run g Q flag c β} {t N : ℚ}

theorem update (h : Represented s.p D M) (d : Rates s) (ht : 0 ≤ t)
    (hg : Grid (D*2) t) (hm : t ≤ N) :
    Represented (s.p.add d.q t ht) (D*2) (M + N) := by
  refine ⟨fun C => (h.elapsed C).update hg (d.binaryTime C),
    fun C => (h.grow C).update hg (d.binaryGrow C),
    fun C v => (h.pay C v).update hg (d.binaryPay C v),fun C => ?_⟩
  change s.p.elapsed C + t * d.q.elapsed C ≤ _
  rcases d.binaryTime C with he | he <;> rw [he] <;> linarith [h.bound C]

end Represented
end PCTSP.Growth
