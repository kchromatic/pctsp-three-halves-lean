module

public import PCTSP.ReverseTransferV10
public import PCTSP.RealLi

@[expose] public section

/-! Exact ordinary metric subtour optimization reduces to the already
verified compact rooted cut LP. Adding one to every nonloop length
implements the degree constraints via parsimony; sufficiently high
prizes force every height to one. No exponential LP rows are needed. -/
namespace PCTSP.RuntimeSubtour
open Finset Model
variable {V : Type} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 1500000

def shifted (d : V → V → ℚ) (a b : V) : ℚ := d a b + if a = b then 0 else 1

theorem shifted_metric {d : V → V → ℚ} (hm : Split.Metric d) : Split.Metric (shifted d) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b; unfold shifted; split <;> linarith [hm.nonneg a b]
  · intro a; simp [shifted,hm.self]
  · intro a b; simp [shifted,hm.symm a b,eq_comm]
  · intro a b c
    by_cases hab : a = b
    · subst b; simp [shifted,hm.self]
    by_cases hbc : b = c
    · subst c; simp [shifted,hm.self]
    by_cases hac : a = c
    · subst c; simp [shifted,hm.self,hab,Ne.symm hab]
      linarith [hm.nonneg a b,hm.nonneg b a]
    · simp [shifted,hab,hbc,hac]; linarith [hm.tri a b c]

def prize (d : V → V → ℚ) (r v : V) : ℚ := 2 * shifted d r v + 1

theorem prize_nonneg {d : V → V → ℚ} (hm : Split.Metric d) (r v : V) : 0 ≤ prize d r v := by
  unfold prize
  linarith [(shifted_metric hm).nonneg r v]

theorem force_heights {c : V × V → ℚ} {π : V → ℚ} {r : V}
    {x : V × V → ℚ} {y : V → ℚ}
    (hf : Feasible (pairs V) r x y)
    (hbig : ∀ v, v ≠ r → 2*c (r,v) < π v)
    (hopt : ∀ x' y', Feasible (pairs V) r x' y' → lp c π y x ≤ lp c π y' x') :
    ∀ v, y v = 1 := by
  intro v
  by_contra hn
  have hvr : v ≠ r := fun hv => hn (hv ▸ hf.hyr)
  let a := 2 * (1-y v)
  have ha : 0 < a := by unfold a; linarith [hf.hy1 v,lt_of_le_of_ne (hf.hy1 v) hn]
  let xx := fun e => x e + if e = (r,v) then a else 0
  let yy := fun u => if u = v then 1 else y u
  have hxx : Feasible (pairs V) r xx yy := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro e; unfold xx; split <;> linarith [hf.hx e]
    · intro u; unfold yy; split <;> linarith [hf.hy0 u]
    · intro u; unfold yy; split <;> linarith [hf.hy1 u]
    · simp [yy,Ne.symm hvr,hf.hyr]
    · intro S hs u hu
      have hh := hf.hcut S hs u hu
      unfold mass at hh ⊢
      simp only [xx,sum_add_distrib,sum_ite_eq']
      by_cases huv : u = v
      · subst u
        have hcross : (r,v) ∈ (pairs V).cut S := by exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨hu,hs⟩⟩
        simp only [hcross,ite_true,yy]
        linarith [hf.hcut S hs v hu]
      · simp only [yy,huv,ite_false]
        split <;> linarith
  have hc : cost c xx = cost c x + c (r,v) * a := by
    simp [cost,xx,mul_add,sum_add_distrib,mul_ite,sum_ite_eq]
  have hp : (∑ u, (1-yy u)*π u) = (∑ u, (1-y u)*π u) - (1-y v)*π v := by
    have H (u : V) : (1-yy u)*π u = (1-y u)*π u - if u = v then (1-y v)*π v else 0 := by
      by_cases h : u = v <;> simp [yy,h]
    simp_rw [H]
    rw [sum_sub_distrib]
    simp
  have hb := hopt xx yy hxx
  change cost c x + (∑ u, (1-y u)*π u) ≤ cost c xx + (∑ u, (1-yy u)*π u) at hb
  rw [hc,hp] at hb
  have hs : 0 < (π v-2*c (r,v)) * (1-y v) := mul_pos (sub_pos.mpr (hbig v hvr)) (by linarith [ha])
  unfold a at hb
  nlinarith only [hb,hs]

theorem cap_eq (x : V × V → ℚ) (S : Finset V) :
    Split.cap x S = mass x ((pairs V).cut S) := by
  unfold Split.cap mass Graph.cut
  rw [sum_filter]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [Split.sep,pairs,ha,hb]

theorem cut_full {r : V} {x : V × V → ℚ} {y : V → ℚ}
    (h : Feasible (pairs V) r x y) (hy : ∀ v, y v = 1) : Split.Feasible univ x := by
  refine ⟨h.hx,?_⟩
  intro S hs
  obtain ⟨⟨a,_,ha⟩,⟨b,_,hb⟩⟩ := hs
  by_cases hr : r ∉ S
  · rw [cap_eq]
    simpa [hy a] using h.hcut S hr a ha
  · rw [← Split.cap_compl,cap_eq]
    simpa [hy b] using h.hcut Sᶜ (by simpa using hr) b (mem_compl.mpr hb)

theorem cut_to_root {x : V × V → ℚ} (hx : Split.Feasible univ x) (r : V) :
    Feasible (pairs V) r x (fun _ => 1) := by
  refine ⟨hx.nn,fun _ => by norm_num,fun _ => le_rfl,rfl,?_⟩
  intro S hr u hu
  rw [← cap_eq]
  simpa using hx.cuts S ⟨⟨u,mem_univ _,hu⟩,⟨r,mem_univ _,hr⟩⟩

theorem singleton_sep_sum (a b : V) :
    (∑ v : V, Split.sep {v} a b) = if a = b then 0 else 2 := by
  by_cases h : a = b
  · subst b; simp only [if_pos rfl]; apply sum_eq_zero; intro v _; unfold Split.sep; split <;> simp_all
  · have hh (v : V) : Split.sep {v} a b =
        (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      by_cases hva : v = a
      · subst v; simp [Split.sep,h,Ne.symm h]
      by_cases hvb : v = b
      · subst v; simp [Split.sep,h,Ne.symm h]
      · simp [Split.sep,hva,hvb,Ne.symm hva,Ne.symm hvb]
    norm_num [hh,sum_add_distrib,h]

theorem shift_length (d : V → V → ℚ) (x : V × V → ℚ) :
    Split.length (shifted d) x = Split.length d x + (∑ v : V, Split.cap x {v})/2 := by
  simp only [Split.length,shifted,mul_add,sum_add_distrib]
  congr 1
  unfold Split.cap
  rw [sum_comm]
  simp_rw [← mul_sum,singleton_sep_sum]
  rw [sum_div]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases h : a = b <;> simp [h]

theorem singleton_lower {x : V × V → ℚ} (hx : Split.Feasible univ x)
    (hV : 1 < Fintype.card V) (v : V) : 2 ≤ Split.cap x {v} := by
  obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp (by simpa using hV : 1 < (univ : Finset V).card)
  apply hx.cuts
  refine ⟨⟨v,mem_univ _,mem_singleton_self _⟩,?_⟩
  by_cases h : a = v
  · exact ⟨b,hb,fun h' => hab (h.trans (mem_singleton.mp h').symm)⟩
  · exact ⟨a,ha,fun h' => h (mem_singleton.mp h')⟩

/-- Erasing the uncharged loops of a rooted LP optimum for the shifted
cost gives an optimal ordinary subtour point. This is valid for any
finite metric with at least two vertices, including zero distances. -/
theorem optimize_subtour {d : V → V → ℚ} (hm : Split.Metric d)
    (hn : 1 < Fintype.card V) (r : V) {x : V × V → ℚ} {y : V → ℚ}
    (hf : Feasible (pairs V) r x y)
    (ho : ∀ a b, Feasible (pairs V) r a b →
      lp (pairCost (shifted d)) (prize d r) y x ≤ lp (pairCost (shifted d)) (prize d r) b a) :
    (∀ v, y v = 1) ∧ Split.Subtour univ (Split.eraseLoops x) ∧
      ∀ q, Split.Subtour univ q → Split.length d (Split.eraseLoops x) ≤ Split.length d q := by
  have hy : ∀ v, y v = 1 := force_heights hf (fun v _ => by simp [pairCost,prize]) ho
  have hx := cut_full hf hy
  have hlp (q : V × V → ℚ) : lp (pairCost (shifted d)) (prize d r) (fun _ => 1) q =
      Split.length (shifted d) q := ReverseTransfer.subtour_value _ _ _
  have hxlp : lp (pairCost (shifted d)) (prize d r) y x = Split.length (shifted d) x := by
    rw [show y = fun _ => 1 from funext hy,hlp]
  have hcost (q : V × V → ℚ) (hq : Split.Feasible univ q) :
      Split.length (shifted d) x ≤ Split.length (shifted d) q := by
    have hh := ho q (fun _ => 1) (cut_to_root hq r)
    rwa [hxlp,hlp] at hh
  obtain ⟨w,hw,hdeg⟩ := Split.fix_all hx hm univ
  have hdegw (v : V) : Split.cap w {v} = 2 := le_antisymm
    (by simpa [Split.quota] using hdeg v (mem_univ _))
    (singleton_lower hw.toFeasible hn v)
  have hshift := hcost w hw.toFeasible
  rw [shift_length,shift_length] at hshift
  have hs : (∑ v, Split.cap w {v}) ≤ ∑ v, Split.cap x {v} :=
    sum_le_sum (fun v _ => hw.cuts_le {v})
  have hsum : (∑ v, Split.cap w {v}) = ∑ v, Split.cap x {v} := by
    linarith [hw.len]
  have hdegx (v : V) : Split.cap x {v} = 2 := by
    have h := Finset.sum_eq_sum_iff_of_le (s := (univ : Finset V))
      (fun a _ => hw.cuts_le {a}) |>.mp hsum v (mem_univ _)
    linarith [hdegw v]
  refine ⟨hy,Split.restricted hx (fun v => by simp [Split.quota,hdegx]) (by simpa using hn),?_⟩
  intro q hq
  have hh := hcost q hq.toFeasible
  rw [shift_length,shift_length] at hh
  rw [Split.erase_cost _ hm]
  simpa [hdegx,fun v => hq.degree v (mem_univ _)] using hh

#print axioms optimize_subtour
end PCTSP.RuntimeSubtour
