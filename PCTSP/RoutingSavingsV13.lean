module

public import PCTSP.RoutingTableV13

@[expose] public section

/-! The table pays each edge marked by at least one small cut exactly once.
All other edges and omitted vertices retain the input approximation factor. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}
variable {ps qs rs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}
variable {π : V → ℚ} {ρ δ : ℚ}
variable {j u m : V × V → ℕ} {a b x y : V} {e : V × V} {A X : Finset V}
variable {I B : Finset V} {h k : ℕ} {β : ℚ} {cities : List V}

def target (d : V → V → ℚ) (π : V → ℚ) (β : ℚ) (E : Finset (V × V))
    (W : Finset V) (n : V × V → ℕ) :=
  β * (travel d n + fee π W) - (β-1)*bill d E n

def Saves (d : V → V → ℚ) (β : ℚ) (m : V × V → ℕ) (I : Finset V)
    (h k : ℕ) (S : Solver V) :=
  ∀ (π : V → ℚ), (∀ x, 0 ≤ π x) → ∀ {ps W n}, Paths (pairs V) ps W n → n ≤ m →
    ps.length ≤ k → score d π (S π ps) ≤ target d π β (paidEdges d I m h) W n

variable {S : Solver V} {D : Finset V} {i : ℕ}

theorem cell_bound (hall : ∀ x, x ∈ cities) (hm : Split.Metric d)
    (hS : Saves d β m I h (k+2*h) S) (hn : ∀ x, 0 ≤ π x)
    (hd : D ∈ masks cities d s) (p : Paths (pairs V) ps W n) (hnm : n ≤ m)
    (hl : ps.length ≤ k+h) (hw : Width d s m h k ps n) (hi : W.card ≤ i) :
    score d (restrictTo π D) (cell cities d s (k+2*h) S π i D ps) ≤
      target d (restrictTo π D) β (paidEdges d (insert s I) m h) W n := by
  induction i generalizing D W n ps
  all_goals
    rcases maximal_prefix d s m h W with hnone|⟨A,hA,hmax⟩
    · have hlen : ps.length ≤ k+2*h := by omega
      apply (cell_default hall hm hd hlen).trans
      have hh := hS _ (restrict_nn hn D) p hnm hlen
      unfold target at *
      rwa [inactive_bill p hnone]
  case zero.inr =>
    obtain ⟨x,hx,_⟩ := hA.2.1
    have := card_pos.mpr (show W.Nonempty from ⟨x,hx⟩)
    omega
  case succ.inr =>
    rename_i i ih
    obtain ⟨qs,rs,X,Y,u,v,j,z,hj,q,r,hx,hy,rfl,rfl⟩ := separate p A
    have hmask := mask_mem hall hA.1
    have htot := width_total z hj hA.1 hnm hl
    have hlu : u ≤ m := by
      intro e
      have := hnm e
      simp only [Pi.add_apply] at this
      change u e ≤ m e
      omega
    have hlv : v ≤ m := by
      intro e
      have := hnm e
      simp only [Pi.add_apply] at this
      change v e ≤ m e
      omega
    obtain ⟨hql,hqw⟩ := width_left z hj hA.1 q hx hw
    have hsm := smaller_left hA hx
    have h1 := ih (mask_inter hd hmask) q hlu hql hqw (by omega)
    have h2 := hS _ (restrict_nn (restrict_nn hn D) Aᶜ) r hlv (by omega)
    apply (cell_split hm hall hn hd hmask (by omega) z htot).trans
    apply (add_le_add_left (add_le_add h1 h2) _).trans_eq
    unfold target
    rw [travel_add,travel_add,fee_partition hx hy,restrict_inter,bill_add,bill_add,
      bridge_bill hA.1 hj,inactive_bill r (inactive_right hmax subset_union_right hy)]
    ring

def pass (cities : List V) (d : V → V → ℚ) (s : V) (w : ℕ) (S : Solver V) :
    Solver V := fun π ps => cell cities d s w S π (Fintype.card V) univ ps

theorem pass_saves (hall : ∀ x, x ∈ cities) (hm : Split.Metric d) (hS : Saves d β m I h (k+2*h) S) :
    Saves d β m (insert s I) h k (pass cities d s (k+2*h) S) := by
  intro π hn ps W n p hnm hl
  have hd : (univ : Finset V) ∈ masks cities d s := by simp [masks]
  have hc := cell_bound hall hm hS hn hd p hnm (by omega) (width_initial hl hnm) (card_le_univ _)
  have he : restrictTo π univ = π := by ext; simp [restrictTo]
  rw [he] at hc
  exact hc


abbrev Family (V : Type) [DecidableEq V] := ℕ → Solver V

def Good (d : V → V → ℚ) (β : ℚ) (F : Family V) :=
  ∀ (k : ℕ) (π : V → ℚ), (∀ x, 0 ≤ π x) → ∀ {ps W n}, Paths (pairs V) ps W n →
    ps.length ≤ k → score d π (F k π ps) ≤ β * (travel d n + fee π W)

def scan (cities : List V) (d : V → V → ℚ) (h : ℕ) (F : Family V) :
    List V → Family V
  | [] => F
  | s::ss => fun k => pass cities d s (k+2*h) (scan cities d h F ss (k+2*h))

theorem scan_saves {F : Family V} (hall : ∀ x, x ∈ cities) (hm : Split.Metric d)
    (hF : Good d β F) (ss : List V) :
    Saves d β m ss.toFinset h k (scan cities d h F ss k) := by
  induction ss generalizing k with
  | nil =>
    intro π hn ps W n p _ hl
    simpa [scan,target,paidEdges,bill] using hF k π hn p hl
  | cons s ss ih =>
    rw [List.toFinset_cons,scan]
    exact pass_saves hall hm ih

def dynamic (cities : List V) (d : V → V → ℚ) (h : ℕ) (F : Family V) :
    Family V := fun k π ps => scan cities d h F (ps.map Prod.fst) k π ps

theorem dynamic_bound {F : Family V} (hall : ∀ x, x ∈ cities) (hm : Split.Metric d)
    (hF : Good d β F) (hn : ∀ x, 0 ≤ π x)
    (p : Paths (pairs V) ps W n) (hl : ps.length ≤ k) :
    score d π (dynamic cities d h F k π ps) ≤
      β * (travel d n + fee π W) - (β-1)*bill d (paidEdges d (starts ps) n h) n :=
  scan_saves hall hm hF _ π hn p le_rfl hl

end PCTSP.RoutingReduction
