module

public import PCTSP.Second
public import PCTSP.Entrances
public import PCTSP.Model

@[expose] public section

/-!
Deriving the input of §6's accounting lemma from the growth facts of
§3.1 and the pruning conclusions of §3.2. In particular the cost of the
attachment is derived, not supplied by the growth.
-/
namespace PCTSP.Second
open Finset First Model
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Accounting data of a growth before choosing the joining edges.
The whole family is used, including sets with no active time. -/
structure Growth (g : Graph V E) (K : Finset V) (c : E → ℚ) (π : V → ℚ) where
  fam : Finset (Finset V)
  elapsed : Finset V → ℚ
  dur : Finset V → ℚ
  pay : Finset V → V → ℚ
  D : Finset E
  equal : ∀ u v : V, (∑ S ∈ fam, if u ∈ S then elapsed S else 0) =
      ∑ S ∈ fam, if v ∈ S then elapsed S else 0
  short : ∀ S ∈ fam, dur S ≤ elapsed S
  outside : ∀ S ∈ fam, 0 < dur S → Disjoint S K
  payNonneg : ∀ S ∈ fam, ∀ v, 0 ≤ pay S v
  payLocal : ∀ S ∈ fam, ∀ v, v ∉ S → pay S v = 0
  time : ∀ S ∈ fam, (∑ v, pay S v) = dur S
  budget : ∀ v, (∑ S ∈ fam, pay S v) ≤ π v / 4
  feasible : ∀ e, load g fam dur e ≤ c e
  tight : ∀ e ∈ D, c e = load g fam dur e

variable {g : Graph V E} {K W R : Finset V} {c : E → ℚ} {π : V → ℚ}
    {J : E → ℚ} {F : Finset E} {head : E → V}

/-- The output relations required of scanning and pruning with marks R. -/
structure Scanned (d : Growth g K c π) (J : E → ℚ) (R W : Finset V) (F : Finset E)
    (head : E → V) : Prop where
  base : K ⊆ R
  endsJ : ∀ e, J e ≠ 0 → g.a e ∈ R ∧ g.b e ∈ R
  marks : R ⊆ W
  sub : F ⊆ d.D
  ends : ∀ e ∈ F, head e = g.a e ∨ head e = g.b e
  kept : ∀ e ∈ F, head e ∈ W
  one : ∀ S ∈ d.fam, enter g F head S ≤ 1
  zero : ∀ S ∈ d.fam, ¬Disjoint S R → enter g F head S = 0
  frozen : ∀ S ∈ d.fam, d.dur S < d.elapsed S → Disjoint S R → ¬Disjoint S W →
    2 ≤ (F ∩ g.cut S).card
  exhausted : ∀ v, v ∉ W → (∑ S ∈ d.fam, d.pay S v) = π v / 4
  erased : ∀ S ∈ d.fam, ∀ v, v ∉ W → d.pay S v ≠ 0 → Disjoint S W

namespace Growth
variable (d : Growth g K c π)

def active : Finset (Finset V) := d.fam.filter fun S => 0 < d.dur S

theorem dur_pos (S : Finset V) (hS : S ∈ d.fam) : 0 ≤ d.dur S := by
  rw [← d.time S hS]
  exact sum_nonneg fun v _ => d.payNonneg S hS v

theorem sum_active (f : Finset V → ℚ)
    (hz : ∀ S ∈ d.fam, d.dur S = 0 → f S = 0) :
    ∑ S ∈ d.active, f S = ∑ S ∈ d.fam, f S := by
  apply sum_subset (filter_subset _ _)
  intro S hs hn
  apply hz S hs
  exact le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hs,h⟩)) (d.dur_pos S hs)

theorem load_active (e : E) : load g d.active d.dur e = load g d.fam d.dur e :=
  d.sum_active _ fun _ _ h => by simp [h]

theorem pay_active (v : V) :
    ∑ S ∈ d.active, d.pay S v = ∑ S ∈ d.fam, d.pay S v := by
  apply d.sum_active
  intro S hs hz
  have hn := d.payNonneg S hs
  have h := single_le_sum (f := d.pay S) (fun u _ => hn u) (mem_univ v)
  rw [d.time S hs, hz] at h
  exact le_antisymm h (hn v)

end Growth

namespace Scanned
variable {d : Growth g K c π} (s : Scanned d J R W F head)
include s

theorem zero_off (S : Finset V) (hw : Disjoint S W) : enter g F head S = 0 := by
  apply Finset.card_eq_zero.mpr
  ext e
  refine ⟨fun he => False.elim ?_, by simp⟩
  obtain ⟨hef, hes⟩ := mem_filter.mp he
  exact disjoint_left.mp hw hes (s.kept e (mem_inter.mp hef).1)

theorem balance (S : Finset V) (hs : S ∈ d.fam) (hi : d.dur S < d.elapsed S) :
    2 * enter g F head S ≤ (F ∩ g.cut S).card := by
  by_cases hr : Disjoint S R
  · by_cases hw : Disjoint S W
    · simp [s.zero_off S hw]
    · have h := s.one S hs
      have j := s.frozen S hs hi hr hw
      omega
  · simp [s.zero S hs hr]

theorem attachment :
    cost c (ind F) ≤ 2 * ∑ S ∈ d.active, d.dur S * (enter g F head S : ℚ) := by
  have hcost : cost c (ind F) = ∑ e ∈ F, c e := by
    unfold cost ind
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [hcost, d.sum_active _ (fun S _ h => by simp [h])]
  exact singleCharge g c d.fam d.elapsed d.dur F head d.equal d.short
    (fun e he => d.tight e (s.sub he)) s.ends s.balance

/-- Assemble the comparison data. The active family and reduced lengths
depend only on the growth. -/
def toData : Data g K W c π J (ind F) where
  sets := d.active
  dur := d.dur
  pay := d.pay
  ent := fun S => enter g F head S
  outside := fun S h => d.outside S (mem_filter.mp h).1 (mem_filter.mp h).2
  payNonneg := fun S h => d.payNonneg S (mem_filter.mp h).1
  payLocal := fun S h => d.payLocal S (mem_filter.mp h).1
  time := fun S h => d.time S (mem_filter.mp h).1
  budget := fun v => (d.pay_active v).le.trans (d.budget v)
  exhausted := fun v hv => (d.pay_active v).trans (s.exhausted v hv)
  erased := fun S h => s.erased S (mem_filter.mp h).1
  loadBound := fun e => (d.load_active e).le.trans (d.feasible e)
  entry := fun S h => by exact_mod_cast s.one S (mem_filter.mp h).1
  noEntry := fun S _ hw => by simp [s.zero_off S hw]
  joinEndpoints := fun e h => ⟨s.marks (s.endsJ e h).1, s.marks (s.endsJ e h).2⟩
  marked := by
    intro S hS e he h
    have hr : ¬ Disjoint S R := by
      intro hd
      exact h.elim (fun h => disjoint_left.mp hd h (s.endsJ e he).1)
        (fun h => disjoint_left.mp hd h (s.endsJ e he).2)
    simp [s.zero S (mem_filter.mp hS).1 hr]
  attach := s.attachment

theorem reduced_eq (e : E) : s.toData.reduced e = c e - load g d.fam d.dur e := by
  change c e - load g d.active d.dur e = _
  rw [d.load_active]

theorem free (e : E) (he : e ∈ d.D) : s.toData.reduced e = 0 := by
  rw [s.reduced_eq, d.tight e he, sub_self]

end Scanned
end PCTSP.Second
