module

public import PCTSP.ExecutableEulerV8
public import PCTSP.Trails
public import PCTSP.TwinRound

@[expose] public section

/-! Exact two-terminal discounted join reduction.  Simultaneous contraction
of the maximal free blocks followed by taking a simple terminal path
eliminates all discount tolls, with no increase in ordinary length. -/
namespace PCTSP.TwoTerminalDiscountV11
open Finset Model
open ExecutableEulerV8
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {s t : V} {J : Finset E}

private theorem route_of_walk {v t : V} {W : Finset V} {z : E → ℕ}
    (h : Walk g v t W z) : ∃ q : Route V E, Valid g v q ∧
      finish v q = t ∧ ExecutableEulerV8.counts q = z := by
  induction h with
  | stay v => exact ⟨[],trivial,rfl,rfl⟩
  | @step v u t e W z adj tail ih =>
    obtain ⟨q,hv,hf,hc⟩ := ih
    exact ⟨(e,u)::q,⟨adj,hv⟩,hf,congrArg (unitEdge e + ·) hc⟩

private theorem suffix_at {v u : V} (q : Route V E) (hv : u ∈ v::q.map Prod.snd)
    (h : Valid g v q) :
    ∃ b : Route V E, b.Sublist q ∧ Valid g u b ∧ finish u b = finish v q ∧
      (u::b.map Prod.snd).Sublist (v::q.map Prod.snd) := by
  induction q generalizing v with
  | nil =>
    have hu : u = v := by simpa using hv
    subst v
    exact ⟨[],List.Sublist.refl _,trivial,rfl,List.Sublist.refl _⟩
  | cons a q ih =>
    obtain ⟨e,w⟩ := a
    rcases List.mem_cons.mp hv with h1|h1
    · subst v
      exact ⟨(e,w)::q,List.Sublist.refl _,h,rfl,List.Sublist.refl _⟩
    · obtain ⟨b,hb,hv,hf,hs⟩ := ih (v := w) h1 h.2
      exact ⟨b,hb.cons _,hv,hf,hs.cons _⟩

private theorem simple_route {v : V} (q : Route V E) (h : Valid g v q) :
    ∃ b : Route V E, b.Sublist q ∧ Valid g v b ∧ finish v b = finish v q ∧
      (v::b.map Prod.snd).Nodup := by
  induction q generalizing v with
  | nil => exact ⟨[],List.Sublist.refl _,trivial,rfl,by simp⟩
  | cons a q ih =>
    obtain ⟨e,w⟩ := a
    obtain ⟨b,hb,hvalid,hfin,hnodup⟩ := ih (v := w) h.2
    by_cases hv : v ∈ w::b.map Prod.snd
    · obtain ⟨a,hs,hva,hfa,hs'⟩ := suffix_at b hv hvalid
      exact ⟨a,(hs.trans hb).cons _,hva,hfa.trans hfin,List.Nodup.sublist hs' hnodup⟩
    · exact ⟨(e,w)::b,hb.cons_cons _,⟨h.1,hvalid⟩,hfin,List.nodup_cons.mpr ⟨hv,hnodup⟩⟩

private theorem counts_sub {p q : Route V E} (h : p.Sublist q) (e : E) :
    ExecutableEulerV8.counts p e ≤ ExecutableEulerV8.counts q e := by
  induction h with
  | slnil => rfl
  | cons a _ ih =>
    obtain ⟨i,w⟩ := a
    simp only [ExecutableEulerV8.counts,Pi.add_apply]
    omega
  | cons_cons a _ ih =>
    obtain ⟨i,w⟩ := a
    simp only [ExecutableEulerV8.counts,Pi.add_apply]
    omega

private theorem cut_cap {v : V} (q : Route V E) (h : Valid g v q) (u : V)
    (hn : (v::q.map Prod.snd).Nodup) : ∑ e ∈ g.cut {u}, ExecutableEulerV8.counts q e ≤ 2 := by
  have aux {a : V} (p : Route V E) (hp : Valid g a p) :
      ∑ e ∈ g.cut {u}, ExecutableEulerV8.counts p e ≤
        (if a = u then 1 else 0) + 2 * (p.map Prod.snd).count u := by
    induction p generalizing a with
    | nil => simp [ExecutableEulerV8.counts]
    | cons h p ih =>
      obtain ⟨i,b⟩ := h
      have hh := ih hp.2
      have hi : (if i ∈ g.cut {u} then 1 else 0) ≤
          (if a = u then 1 else 0) + (if b = u then 1 else 0) := by
        rcases hp.1 with h|h
        · rcases h with ⟨ha,hb⟩
          simp [Graph.cut,ha,hb]
          by_cases h₁ : a = u <;> by_cases h₂ : b = u <;> simp [h₁,h₂]
        · rcases h with ⟨ha,hb⟩
          simp [Graph.cut,ha,hb]
          by_cases h₁ : a = u <;> by_cases h₂ : b = u <;> simp [h₁,h₂]
      simp only [ExecutableEulerV8.counts,Pi.add_apply,sum_add_distrib,unit_sum,List.map_cons,List.count_cons]
      by_cases ha : a = u <;> by_cases hb : b = u <;>
        simp [ha,hb,beq_iff_eq] at hi hh ⊢ <;> (try omega) <;> simp_all <;> omega
  have hq := aux q h
  have hn' : (v::q.map Prod.snd).count u ≤ 1 := List.nodup_iff_count_le_one.mp hn _
  simp only [List.count_cons] at hn'
  by_cases hv : v = u <;> simp [hv,beq_iff_eq] at hq hn' ⊢ <;> omega

/-- A two-terminal join contains a two-terminal join of degree ≤2 at
every vertex.  Parallel edges and loops do not require exceptions. -/
theorem subjoin (hst : s ≠ t) (h : Join g {s,t} J) :
    ∃ Q ⊆ J, Join g {s,t} Q ∧ ∀ v, (Q ∩ g.cut {v}).card ≤ 2 := by
  obtain ⟨b,hb,W,n,r,hw,_,hr⟩ := Matching.peel (T := {t})
    (by simpa using hst) (Matching.bits_parity h)
  have he : b = t := by simpa using hb
  subst b
  obtain ⟨q,hq,hf,hc⟩ := route_of_walk hw
  obtain ⟨p,hsub,hp,hf',hn⟩ := simple_route q hq
  let Q := Matching.cancel (ExecutableEulerV8.counts p)
  have hQ : Q ⊆ J := by
    apply Matching.cancel_subset
    intro e he
    have hh := counts_sub hsub e
    rw [hc] at hh
    have hh' := congrFun hr e
    simp only [Pi.add_apply] at hh'
    by_contra hmem
    simp [Matching.bits,hmem] at hh'
    omega
  have hw' := toWalk s p hp
  rw [hf',hf] at hw'
  have hpair := (Matching.pair_walk hw' (T := ∅) (r := 0)
    (by simpa using hst) (by simp)).mpr (by simp [Matching.Parity])
  have hj : Join g {s,t} Q := by
    exact Matching.cancel_join (by simpa using hpair)
  refine ⟨Q,hQ,hj,fun v => ?_⟩
  have hc' := cut_cap p hp v hn
  calc
    (Q ∩ g.cut {v}).card = ∑ e ∈ g.cut {v}, Matching.bits Q e := by
      simp [Matching.bits,Finset.sum_boole,inter_comm]
    _ ≤ ∑ e ∈ g.cut {v}, ExecutableEulerV8.counts p e := by
      apply sum_le_sum
      intro e _
      by_cases he : e ∈ Q
      · have hh : ExecutableEulerV8.counts p e % 2 = 1 := (mem_filter.mp he).2
        simp [Matching.bits,he]
        omega
      · simp [Matching.bits,he]
    _ ≤ 2 := hc'

variable [Fintype V] {U : Finset (Finset V)} {l : E → ℚ} {w : Finset V → ℚ}

/-- Any two-terminal join can be repaired to one crossing every
region at most twice, preserving its ordinary length bound. -/
theorem toll_free (hst : s ≠ t) (h : Join g {s,t} J)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint ({s,t} : Finset V) A)
    (hf : Contraction.FreeInterior g U l) (hl : ∀ e, 0 ≤ l e) :
    ∃ H, Join g {s,t} H ∧ Minimal g {s,t} H ∧ cost l (ind H) ≤ cost l (ind J) ∧
      ∀ C ∈ U, mass (ind H) (g.cut C) ≤ 2 := by
  let B := TwinStep.tops U
  have hB : Contraction.Blocks B := TwinStep.tops_disjoint lam
  have hBU : B ⊆ U := filter_subset _ _
  have htB : ∀ A ∈ B, Disjoint ({s,t} : Finset V) A :=
    fun A ha => ht A (hBU ha)
  have hj : Join (TwinStep.contract g B) (TwinStep.tags {s,t}) J := by
    intro R
    rw [TwinStep.pull_cut,TwinStep.pull_count htB]
    exact h _
  have htags : TwinStep.tags ({s,t} : Finset V) = {({s} : Finset V),{t}} := by
    simp [TwinStep.tags]
  have hst' : ({s} : Finset V) ≠ {t} := fun a => hst (singleton_injective a)
  obtain ⟨Q,hQ,hjQ,hcap⟩ := subjoin hst' (by rwa [htags] at hj)
  rw [← htags] at hjQ
  obtain ⟨G,hG,hcost,hinside⟩ := TwinStep.restore hB hBU ht hl
    (Contraction.lift_of_free lam hf) hjQ (fun A _ => hcap A)
  obtain ⟨H,hHG,hH,hmin⟩ := TwinStep.cycle_prune hG
  have cost_mono {I K : Finset E} (hsub : I ⊆ K) : cost l (ind I) ≤ cost l (ind K) := by
    rw [cost_ind,cost_ind]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hl e)
  refine ⟨H,hH,hmin,(cost_mono hHG).trans (hcost.trans (cost_mono hQ)),?_⟩
  intro C hc
  obtain ⟨A,ha,hca⟩ := TwinStep.covered hc
  apply le_trans _ (hinside A ha C hc hca)
  rw [mass_ind,mass_ind]
  exact_mod_cast card_le_card (inter_subset_inter hHG (Subset.refl (g.cut C)))

/-- The discounted and ordinary minimum values coincide when there
are exactly two terminals, for arbitrary nested free regions.  The
second bound also gives the manuscript's fractional comparison. -/
theorem exact_reduction (hst : s ≠ t)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint ({s,t} : Finset V) A)
    (hf : Contraction.FreeInterior g U l) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C)
    (h : Join g {s,t} J) (hopt : ∀ Q, Join g {s,t} Q → cost l (ind J) ≤ cost l (ind Q)) :
    ∃ H, Best g {s,t} l U w H ∧ Minimal g {s,t} H ∧
      score g l U w H = cost l (ind J) ∧
      (∀ z, EJ.Feas g {s,t} z → score g l U w H ≤ Interpolation.energy g l U w z) := by
  obtain ⟨H,hH,hmin,hcost,htoll⟩ := toll_free hst h lam ht hf hl
  have hcost' := le_antisymm hcost (hopt H hH)
  have hscore : score g l U w H = cost l (ind J) := by
    unfold score
    rw [hcost',sum_eq_zero (fun C hc => by rw [max_eq_right (sub_nonpos.mpr (htoll C hc)),mul_zero]),add_zero]
  have hb : Best g {s,t} l U w H := by
    refine ⟨hH,fun Q hQ => ?_⟩
    rw [hscore]
    refine le_trans (hopt Q hQ) ?_
    unfold score
    exact le_add_of_nonneg_right (sum_nonneg fun C hc => mul_nonneg (hw C hc) (le_max_right _ _))
  exact ⟨H,hb,hmin,hscore,fun z hz => TwinStep.best_le_fractional lam ht hf hl hw hb hz⟩

#print axioms subjoin
#print axioms toll_free
#print axioms exact_reduction
end PCTSP.TwoTerminalDiscountV11
