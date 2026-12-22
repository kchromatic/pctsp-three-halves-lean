module

public import PCTSP.RuntimeSubtourRealV11

@[expose] public section

/-! The spanning-tree-polytope input used by metric TSP rounding
can be obtained natively from the exact subtour point. This file
certifies its base inequalities, not existence or sampling of the
maximum-entropy distribution over spanning trees. -/
namespace PCTSP.RuntimeSubtour
open Finset Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow
set_option maxHeartbeats 1500000
section Tree
variable {V : Type} [Fintype V] [DecidableEq V]
def internal (q : V × V → ℚ) (S : Finset V) : ℚ :=
  ∑ e, if e.1 ∈ S ∧ e.2 ∈ S then q e else 0
def treeScale (q : V × V → ℚ) (e : V × V) : ℚ :=
  ((Fintype.card V : ℚ)-1)/(Fintype.card V) * q e

/-- Base-polytope inequalities on the graph of labelled undirected pairs. -/
structure TreeBase (q : V × V → ℚ) : Prop where
  nn : ∀ e, 0 ≤ q e
  loops : ∀ v, q (v,v) = 0
  total : ∑ e, q e = (Fintype.card V : ℚ)-1
  rank : ∀ S : Finset V, S.Nonempty → internal q S ≤ (S.card : ℚ)-1

theorem subtour_loops {q : V × V → ℚ} (hq : Split.Subtour univ q) (a : V) :
    q (a,a) = 0 := by
  by_contra h
  exact (hq.supp a a (lt_of_le_of_ne (hq.nn _) (Ne.symm h))).2.2 rfl

theorem singleton_sep (a b v : V) (hne : a ≠ b) :
    Split.sep {v} a b = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  by_cases hva : v = a
  · subst v; simp [Split.sep,hne,Ne.symm hne]
  · by_cases hvb : v = b
    · subst v; simp [Split.sep,hne,Ne.symm hne]
    · simp [Split.sep,hva,hvb,Ne.symm hva,Ne.symm hvb]

theorem partial_degree_sum {q : V × V → ℚ} (hq : Split.Subtour univ q) (S : Finset V) :
    2*(S.card : ℚ) = 2*internal q S + Split.cap q S := by
  have H (e : V × V) : q e * (∑ v ∈ S, Split.sep {v} e.1 e.2) =
      2*(if e.1 ∈ S ∧ e.2 ∈ S then q e else 0) + q e * Split.sep S e.1 e.2 := by
    rcases e with ⟨a,b⟩
    by_cases h : a = b
    · subst b; simp [subtour_loops hq a]
    · simp only [singleton_sep a b _ h,sum_add_distrib,sum_ite_eq']
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha,hb,Split.sep] <;> ring
  calc
    _ = ∑ v ∈ S, Split.cap q {v} := by
      simp only [hq.degree _ (mem_univ _),sum_const,nsmul_eq_mul]
      ring
    _ = ∑ e : V × V, q e * ∑ v ∈ S, Split.sep {v} e.1 e.2 := by
      unfold Split.cap
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = _ := by
      simp [H,internal,Split.cap,sum_add_distrib,mul_sum]

theorem subtour_total {q : V × V → ℚ} (hq : Split.Subtour univ q) :
    ∑ e, q e = (Fintype.card V : ℚ) := by
  have h := partial_degree_sum hq univ
  simp [internal,Split.cap,Split.sep] at h
  linarith

theorem treeScale_base {q : V × V → ℚ} (hq : Split.Subtour univ q)
    (hn : 1 < Fintype.card V) : TreeBase (treeScale q) := by
  have hnR : (1:ℚ) < Fintype.card V := by exact_mod_cast hn
  have hpos : (0:ℚ) < Fintype.card V := by linarith
  let s : ℚ := ((Fintype.card V : ℚ)-1)/(Fintype.card V)
  have hs : 0 ≤ s := div_nonneg (by linarith) hpos.le
  have hs' : s ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  have hsum : ∑ e, treeScale q e = (Fintype.card V : ℚ)-1 := by
    simp only [treeScale,← mul_sum,subtour_total hq]
    exact div_mul_cancel₀ _ (ne_of_gt hpos)
  refine ⟨fun e => mul_nonneg hs (hq.nn e),fun v => by simp [treeScale,subtour_loops hq v],hsum,?_⟩
  intro S hS
  by_cases h : S = univ
  · subst S; simpa [internal] using hsum.le
  · have hnot : ∃ v, v ∉ S := by
      by_contra! h'
      exact h (eq_univ_of_forall h')
    obtain ⟨a,ha⟩ := hS
    obtain ⟨b,hb⟩ := hnot
    have hc := hq.cuts S ⟨⟨a,mem_univ _,ha⟩,⟨b,mem_univ _,hb⟩⟩
    have hdeg := partial_degree_sum hq S
    have hi : internal q S ≤ (S.card : ℚ)-1 := by linarith
    have hmono : internal (treeScale q) S ≤ internal q S := by
      unfold internal
      apply sum_le_sum
      intro e _
      by_cases he : e.1 ∈ S ∧ e.2 ∈ S
      · simp only [he,if_true,treeScale]
        exact mul_le_of_le_one_left (hq.nn e) hs'
      · simp [he]
    exact hmono.trans hi

theorem treeScale_cost (d : V → V → ℚ) (q : V × V → ℚ) :
    Split.length d (treeScale q) =
      ((Fintype.card V : ℚ)-1)/(Fintype.card V) * Split.length d q := by
  unfold Split.length treeScale
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  ring
end Tree

def treeTape (z : GivenInput) : List ℚ :=
  z.2.map fun t => (((z.1.length : ℚ)-1)/(z.1.length : ℚ))*t

theorem treeTape_time : ComputableInPolyTime treeTape givenInputEnc (encList encRat) := by
  let x := id' (encIn := encProd givenInputEnc encRat)
  have n := rat_natCast.comp (unary_to_binary.comp (length_list' x.fst'.fst'))
  exact mapWithInput (snd matrixEnc (encList encRat)) (rat_mul' (rat_div' (rat_sub' n (const 1)) n) x.snd')

theorem treeTape_spec {n : ℕ} (d : Fin n → Fin n → ℚ) (q : Fin n × Fin n → ℚ) :
    treeTape (packMatrix d,(enumE n).map q) = (enumE n).map (treeScale q) := by
  simp [treeTape,packMatrix_length,treeScale,List.map_map,Function.comp_def]

/-- End-to-end native computation of a length-normalized point in the
spanning tree base polytope, from a finite rational matrix. -/
def solveTree (D : MatrixTape) : List ℚ :=
  treeTape (D,(solve D).2)

theorem solveTree_time : ComputableInPolyTime solveTree matrixEnc (encList encRat) :=
  treeTape_time.comp (id'.prod solve_time.snd')

theorem solveTree_spec {n : ℕ} (d : Fin n → Fin n → ℚ) (hm : Split.Metric d) (hn : 1 < n) :
    ∃ q : Fin n × Fin n → ℚ, Split.Subtour univ q ∧
      (∀ z, RealSubtour z → (Split.length d q : ℝ) ≤ realLength d z) ∧
      solveTree (packMatrix d) = (enumE n).map (treeScale q) ∧
      TreeBase (treeScale q) ∧
      Split.length d (treeScale q) = ((n:ℚ)-1)/n * Split.length d q := by
  obtain ⟨q,hq,hf,hmin⟩ := solve_real_spec d hm hn
  refine ⟨q,hf,hmin,?_,treeScale_base hf (by simpa using hn),?_⟩
  · unfold solveTree
    rw [hq]
    exact treeTape_spec d q
  · simpa using treeScale_cost d q

#print axioms solveTree_spec
#print axioms solveTree_time
end PCTSP.RuntimeSubtour
