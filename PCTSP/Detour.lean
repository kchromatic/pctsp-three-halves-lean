module

public import PCTSP.Optimize
public import PCTSP.CutParity
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! Section 6.4. The ten-point example. Each half-cycle containing 0
but not 5 gives an odd cut; these five cuts realize the cyclic distance.
We use them twice, with two different prices. -/

namespace PCTSP.Detour
open Finset Model

abbrev V := Fin 10
abbrev E := {e : V × V // e.1 < e.2}
def g : Graph V E := ⟨fun e => e.val.1,fun e => e.val.2⟩
def T : Finset V := {0,5}
def A : Finset (Finset V) := {{6},{7},{8},{9}}
def R : Finset (Finset V) :=
  {{0,1,2,3,4},{0,1,2,3,9},{0,1,2,8,9},{0,1,7,8,9},{0,6,7,8,9}}
def ends : Finset (Finset V) := {{0},{5}}

def link (i j : V) (h : i < j := by decide) : E := ⟨(i,j),h⟩
def chord : Finset E := {link 0 5}
def lower : Finset E := {link 0 9,link 8 9,link 7 8,link 6 7,link 5 6}
def upper : Finset E := {link 0 1,link 1 2,link 2 3,link 3 4,link 4 5}

def distance (e : E) : ℕ :=
  let d := (g.b e).val - (g.a e).val
  min d (10-d)
def c (e : E) : ℚ := 18 * (distance e : ℚ) + 1
def hits (D : Finset (Finset V)) (e : E) : ℕ := (D.filter (fun S =>
    (g.a e ∈ S ∧ g.b e ∉ S) ∨ (g.b e ∈ S ∧ g.a e ∉ S))).card

set_option maxHeartbeats 3000000 in
/-- A finite verification on the 45 edges, entirely in natural numbers. -/
theorem edge_table : ∀ e : E,
    distance e = hits R e ∧ hits A e + hits ends e ≤ distance e + 1 ∧
    (hits A e + hits ends e = distance e + 1 ↔ e ∈ lower) ∧
    hits A e ≤ 2 ∧ 1 ≤ distance e := by decide

theorem geometry : R.card = 5 ∧ ends.card = 2 ∧ A.card = 4 ∧
    (∀ S ∈ R, (T ∩ S).card % 2 = 1) ∧
    (∀ S ∈ ends, (T ∩ S).card % 2 = 1) := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro S hs
    simp only [R,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro S hs
    simp only [ends,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl <;> decide

theorem load_hits (D : Finset (Finset V)) (w : ℚ) (e : E) :
    Second.load g D (fun _ => w) e = w * hits D e := by
  simp [Second.load,Graph.cut,hits,← sum_filter,nsmul_eq_mul,mul_comm]


def degree (J : Finset E) (v : V) :=
  (J.filter (fun e => g.a e = v ∨ g.b e = v)).card

theorem degree_eq (J : Finset E) (v : V) :
    (J ∩ g.cut {v}).card = degree J v := by
  apply congrArg Finset.card
  ext e
  have hn : g.a e ≠ g.b e := ne_of_lt e.property
  by_cases ha : g.a e = v
  · have hb : g.b e ≠ v := fun h => hn (ha.trans h.symm)
    simp [Graph.cut,ha,hb]
  · simp [Graph.cut,ha]

set_option maxHeartbeats 1500000 in
theorem paths : Join g T lower ∧ Join g T chord ∧ Join g T upper := by
  have he : ∀ v : V, degree lower v % 2 = (T ∩ {v}).card % 2 ∧
      degree chord v % 2 = (T ∩ {v}).card % 2 ∧
      degree upper v % 2 = (T ∩ {v}).card % 2 := by decide
  refine ⟨Contraction.of_singletons ?_,Contraction.of_singletons ?_,
    Contraction.of_singletons ?_⟩
  · intro v; rw [Contraction.n,degree_eq]; exact (he v).1
  · intro v; rw [Contraction.n,degree_eq]; exact (he v).2.1
  · intro v; rw [Contraction.n,degree_eq]; exact (he v).2.2

theorem lower_degree : ∀ S ∈ A, mass (ind lower) (g.cut S) = 2 := by
  intro S hs
  rw [mass_ind]
  simp only [A,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> rw [degree_eq] <;> decide

theorem path_cost {H : Finset E} (hn : H.card = 5)
    (hd : ∀ e ∈ H, distance e = 1) : cost c (ind H) = 95 := by
  rw [cost_ind]
  calc (∑ e ∈ H, c e) = ∑ _e ∈ H, (19 : ℚ) := by
          apply sum_congr rfl
          intro e he
          norm_num [c,hd e he]
       _ = 95 := by norm_num [sum_const,nsmul_eq_mul,hn]

theorem path_costs : cost c (ind lower) = 95 ∧ cost c (ind upper) = 95 ∧
    cost c (ind chord) = 91 := by
  refine ⟨path_cost (by decide) ?_,path_cost (by decide) ?_,?_⟩
  · intro e he
    simp only [lower,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro e he
    simp only [upper,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [cost_ind,chord,sum_singleton,c,show distance (link 0 5) = 5 by decide]
    norm_num

def reduced (e : E) := c e - Second.load g A (fun _ => 25/4) e

theorem positive_reduced (e : E) : 0 < reduced e := by
  obtain ⟨_,_,_,ha,hd⟩ := edge_table e
  unfold reduced c
  rw [load_hits]
  have h1 : (hits A e : ℚ) ≤ 2 := by exact_mod_cast ha
  have h2 : (1 : ℚ) ≤ distance e := by exact_mod_cast hd
  linarith

theorem score_expansion (J : Finset E) :
    score g reduced A (fun _ => 25/4) J = cost c (ind J) +
    ∑ S ∈ A, ((25/4) * max (mass (ind J) (g.cut S) - 2) 0 -
      (25/4) * mass (ind J) (g.cut S)) := by
  have he : cost reduced (ind J) = cost c (ind J) -
      cost (Second.load g A (fun _ => 25/4)) (ind J) := by
    simp [cost,reduced,sub_mul,sum_sub_distrib]
  rw [score,he,Second.sum_load,sum_sub_distrib]
  ring

theorem lower_score : score g reduced A (fun _ => 25/4) lower = 45 := by
  rw [score_expansion,path_costs.1]
  have he : ∀ S ∈ A, (25/4) * max (mass (ind lower) (g.cut S) - 2) 0 -
      (25/4) * mass (ind lower) (g.cut S) = -(25/2) := by
    intro S hs
    rw [lower_degree S hs]
    norm_num
  rw [sum_congr rfl he]
  norm_num [sum_const,nsmul_eq_mul,geometry.2.2.1]


/-- Every indicated odd cut costs at least its price. -/
theorem paid {J : Finset E} (h : Join g T J) (D : Finset (Finset V)) (w : ℚ)
    (hw : 0 ≤ w) (ho : ∀ S ∈ D, (T ∩ S).card % 2 = 1) :
    w * D.card ≤ cost (Second.load g D (fun _ => w)) (ind J) := by
  rw [Second.sum_load]
  calc w * D.card = ∑ _S ∈ D, w := by simp [mul_comm]
       _ ≤ _ := by
         apply sum_le_sum
         intro S hs
         rw [mass_ind]
         apply le_mul_of_one_le_right hw
         have hm := (h S).trans (ho S hs)
         exact_mod_cast (show 1 ≤ (J ∩ g.cut S).card by omega)

theorem chord_bound {J : Finset E} (h : Join g T J) :
    90 + (J.card : ℚ) ≤ cost c (ind J) := by
  have he : c = fun e => Second.load g R (fun _ => 18) e + 1 := by
    funext e
    rw [c,load_hits,(edge_table e).1]
  have hp := paid h R 18 (by norm_num) geometry.2.2.2.1
  rw [he,cost_ind,sum_add_distrib]
  rw [cost_ind,geometry.1] at hp
  norm_num [nsmul_eq_mul] at hp ⊢
  linarith

theorem unique_shortest {J : Finset E} (h : Join g T J) (hc : cost c (ind J) ≤ 91) :
    J = chord := by
  have hd (v : V) (hv : v ∈ T) : 1 ≤ degree J v := by
    have hh := h {v}
    rw [degree_eq,inter_eq_right.mpr (singleton_subset_iff.mpr hv),card_singleton] at hh
    omega
  have hu := hd 0 (by decide)
  have hv := hd 5 (by decide)
  have hn : (J.card : ℚ) ≤ 1 := by linarith [chord_bound h]
  have hh : J.card ≤ 1 := by exact_mod_cast hn
  obtain ⟨e,he⟩ := card_pos.mp hu
  obtain ⟨f,hf⟩ := card_pos.mp hv
  obtain ⟨hej,ha⟩ := mem_filter.mp he
  obtain ⟨hfj,hb⟩ := mem_filter.mp hf
  have heq := card_le_one.mp hh f hfj e hej
  subst f
  have hlt : g.a e < g.b e := e.property
  have hno : g.b e ≠ 0 := by
    intro h
    rw [h] at hlt
    exact (not_lt_of_ge (Fin.zero_le _)) hlt
  have hzero := ha.resolve_right hno
  have his : e = link 0 5 := by
    apply Subtype.ext
    apply Prod.ext
    · change g.a e = 0
      exact hzero
    · change g.b e = 5
      rcases hb with h|h
      · rw [hzero] at h; exact (by decide : (0 : V) ≠ 5) h |>.elim
      · exact h
  subst e
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hej)
    (by simpa using hh)).symm

/-- Dual edge prices. A lower-path edge is the only kind with no slack. -/
def price (e : E) :=
  Second.load g R (fun _ => 17) e + Second.load g ends (fun _ => 1) e +
    Second.load g A (fun _ => 1) e

theorem edge_slack (e : E) : price e ≤ c e ∧ (price e = c e ↔ e ∈ lower) := by
  obtain ⟨hd,hb,he,_⟩ := edge_table e
  have hb' : (hits A e : ℚ) + hits ends e ≤ distance e + 1 := by exact_mod_cast hb
  have he' : (hits A e : ℚ) + hits ends e = distance e + 1 ↔ e ∈ lower := by
    rw [← he]
    norm_cast
  unfold price c
  rw [load_hits,load_hits,load_hits,← hd]
  refine ⟨by linarith,?_⟩
  rw [← he']
  constructor <;> intro h <;> linarith

theorem dual_estimate {J : Finset E} (h : Join g T J) :
    45 + (cost c (ind J) - cost price (ind J)) ≤
      score g reduced A (fun _ => 25/4) J := by
  have hr := paid h R 17 (by norm_num) geometry.2.2.2.1
  have ht := paid h ends 1 (by norm_num) geometry.2.2.2.2
  rw [geometry.1] at hr
  rw [geometry.2.1] at ht
  have hp : cost price (ind J) = cost (Second.load g R (fun _ => 17)) (ind J) +
      cost (Second.load g ends (fun _ => 1)) (ind J) +
      ∑ S ∈ A, mass (ind J) (g.cut S) := by
    have he := Second.sum_load g A (fun _ => 1) (ind J)
    simp only [one_mul] at he
    rw [← he]
    simp [price,cost,add_mul,sum_add_distrib]
  have hl : ∑ _S ∈ A, (-21/2 : ℚ) ≤ ∑ S ∈ A, (mass (ind J) (g.cut S) +
      ((25/4) * max (mass (ind J) (g.cut S) - 2) 0 -
      (25/4) * mass (ind J) (g.cut S))) := by
    apply sum_le_sum
    intro S _
    have hl := le_max_left (mass (ind J) (g.cut S) - 2) 0
    have hh := le_max_right (mass (ind J) (g.cut S) - 2) 0
    linarith
  rw [sum_const,nsmul_eq_mul,geometry.2.2.1,sum_add_distrib] at hl
  rw [score_expansion,hp,sum_sub_distrib]
  norm_num at hr ht hl
  linarith only [hr,ht,hl]

theorem discounted_best : Best g T reduced A (fun _ => 25/4) lower := by
  refine ⟨paths.1,?_⟩
  intro J h
  have hs : cost price (ind J) ≤ cost c (ind J) := by
    rw [cost_ind,cost_ind]
    exact sum_le_sum (fun e _ => (edge_slack e).1)
  rw [lower_score]
  linarith [dual_estimate h]

/-- The five cuts separate the five lower-path edges individually. -/
theorem exposes : ∀ e ∈ lower, ∃ S ∈ R, lower ∩ g.cut S = {e} := by
  intro e he
  simp only [lower,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact ⟨{0,1,2,3,4},by decide,by decide⟩
  · exact ⟨{0,1,2,3,9},by decide,by decide⟩
  · exact ⟨{0,1,2,8,9},by decide,by decide⟩
  · exact ⟨{0,1,7,8,9},by decide,by decide⟩
  · exact ⟨{0,6,7,8,9},by decide,by decide⟩

theorem unique_discounted {J : Finset E} (h : Join g T J)
    (hc : score g reduced A (fun _ => 25/4) J ≤ 45) : J = lower := by
  have he : cost c (ind J) ≤ cost price (ind J) := by linarith [dual_estimate h]
  rw [cost_ind,cost_ind] at he
  have hle : ∀ e ∈ J, price e ≤ c e := fun e _ => (edge_slack e).1
  have eq := (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) he)
  have hs : J ⊆ lower := fun e he => (edge_slack e).2.mp (eq e he)
  refine Subset.antisymm hs ?_
  intro e he
  obtain ⟨S,hS,hx⟩ := exposes e he
  have ho := (h S).trans (geometry.2.2.2.1 S hS)
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (J ∩ g.cut S).card by omega)
  have hf' : f ∈ lower ∩ g.cut S := inter_subset_inter hs (Subset.refl _) hf
  rw [hx,mem_singleton] at hf'
  exact hf' ▸ (mem_inter.mp hf).1

theorem comparison :
    cost c (ind upper) + cost c (ind chord) + 4*25 = 286 ∧
    cost c (ind upper) + cost c (ind lower) = 190 ∧
    (3/2 : ℚ) * 190 < 286 := by
  rw [path_costs.1,path_costs.2.1,path_costs.2.2]
  norm_num

end PCTSP.Detour
