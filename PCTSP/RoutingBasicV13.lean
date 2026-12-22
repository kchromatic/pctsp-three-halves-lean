module

public import PCTSP.RoutingChoiceV13

@[expose] public section

/-! First routing candidate. Enumerate bounded descriptions of regions and
splits of the demand list. A leaf attaches direct edges to a rooted PCTSP tour. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}
variable {ps qs rs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}
variable {π : V → ℚ} {ρ δ : ℚ}

structure Loop (s : V) where
  sites : Finset V
  used : V × V → ℕ
  rest : List V
  track : Trace (pairs V) s s (s::rest) used
  site_eq : (s::rest).toFinset = sites
  simple : (s::rest).Nodup

abbrev Root (V : Type) [DecidableEq V] := (V → ℚ) → (s : V) → Loop s
abbrev Solver (V : Type) [DecidableEq V] := (V → ℚ) → (ps : List (V × V)) → Answer ps

def RootCorrect (d : V → V → ℚ) (ρ : ℚ) (R : Root V) : Prop :=
  ∀ (π : V → ℚ), (∀ x, 0 ≤ π x) → ∀ (s : V) (W : Finset V) (n : V × V → ℕ),
    Walk (pairs V) s s W n →
    travel d (R π s).used + fee π (R π s).sites ≤ ρ * (travel d n + fee π W)

def attach (R : Root V) (π : V → ℚ) : (ps : List (V × V)) → Answer ps
  | [] => emptyAnswer
  | (a,b)::ps =>
    let l := R π a
    let z := directAnswer ps
    let e := unitEdge (a,b)
    ⟨(l.sites ∪ {a,b}) ∪ z.sites,(l.used + e) + z.used,
      (l.rest ++ [a])::z.blocks,by
        have h : visited (a::(l.rest ++ [a])) b = l.sites ∪ {a,b} := by
          rw [← l.site_eq]
          ext x; simp [visited]; tauto
        rw [← h]
        exact .cons (l.track.append (directTrace a b)) z.tracks⟩

theorem attach_le (hn : ∀ x, 0 ≤ π x) {R : Root V} (hr : RootCorrect d ρ R)
    (w : Walk (pairs V) s s W n) (t : V) (ps : List (V × V)) :
    score d π (attach R π ((s,t)::ps)) ≤ ρ * (travel d n + fee π W) +
      distance d ((s,t)::ps) := by
  have hm : (R π s).sites ⊆ (attach R π ((s,t)::ps)).sites :=
    subset_union_left.trans subset_union_left
  have hl := fee_mono hn hm
  simp only [score,attach,travel_add,travel_unit,direct_travel] at hl ⊢
  change _ ≤ _ + (d s t + distance d ps)
  linarith [hr π hn s W n w]

abbrev Guess (V : Type) := (List (V × V) × List (V × V)) × (List V × (V × V))

def guesses (cities : List V) (k h : ℕ) : List (Guess V) :=
  let edges := cities.product cities
  let ws := words edges k
  (ws.product ws).product ((words cities (k*(h+2))).product edges)

theorem mem_guesses {cities : List V} (hall : ∀ x, x ∈ cities)
    {k h : ℕ} (hq : qs.length ≤ k) (hr : rs.length ≤ k)
    {C : Finset V} (hc : C.card ≤ k*(h+2)) (r : V × V) :
    ((qs,rs),(C.toList,r)) ∈ guesses cities k h := by
  have hed : ∀ x, x ∈ cities.product cities := by simp [hall]
  exact List.mem_product.mpr ⟨List.mem_product.mpr ⟨mem_words hed hq,mem_words hed hr⟩,
    List.mem_product.mpr ⟨mem_words hall (by simpa using hc),hed r⟩⟩

def splitTrial (d : V → V → ℚ) (solve : Solver V) (π : V → ℚ)
    (ps : List (V × V)) (g : Guess V) : Answer ps :=
  if h : ps.Perm (g.1.1 ++ g.1.2) then
    let A := region d g.2.1.toFinset g.2.2
    combine h (solve (restrictTo π A) g.1.1) (solve (restrictTo π Aᶜ) g.1.2)
  else directAnswer ps

def basic (cities : List V) (d : V → V → ℚ) (R : Root V) (h : ℕ) : ℕ → Solver V
  | 0 => attach R
  | k+1 => fun π ps =>
    best d π (attach R π ps)
      ((guesses cities ps.length h).map (splitTrial d (basic cities d R h k) π ps))

variable {cities : List V} {R : Root V}
variable {h k : ℕ} {I : Finset V} {m : V × V → ℕ}

theorem split_le (hall : ∀ x, x ∈ cities) (hn : ∀ x, 0 ≤ π x)
    (pe : ps.Perm (qs ++ rs)) {C : Finset V} (hc : C.card ≤ ps.length*(h+2))
    (r : V × V) :
    score d π (basic cities d R h (k+1) π ps) ≤
      score d (restrictTo π (region d C r)) (basic cities d R h k (restrictTo π (region d C r)) qs) +
      score d (restrictTo π (region d C r)ᶜ) (basic cities d R h k (restrictTo π (region d C r)ᶜ) rs) := by
  have hp := pe.length_eq
  rw [List.length_append] at hp
  have hg := mem_guesses (qs := qs) (rs := rs) hall (by omega) (by omega) hc r
  rw [basic]
  refine (best_le _ _ _ (Or.inr (List.mem_map_of_mem hg))).trans ?_
  simp only [splitTrial,dite_eq_left pe,toList_toFinset]
  exact combine_le hn _ pe _ _

def allowance (ρ δ B S : ℚ) (q : ℕ) := ρ * (B + 3*S + 4*q*δ) + S + q*δ

local notation "A₀" => paidEdges d I m h

theorem cluster_le (hd : Split.Metric d) (hn : ∀ x, 0 ≤ π x)
    (hr : RootCorrect d ρ R) (hr0 : 0 ≤ ρ) (c : Cluster d δ ps W n)
    (hi : starts ps ⊆ I) (hδ : travel d m / (h+1 : ℚ) ≤ δ) :
    score d π (attach R π ps) ≤
      allowance ρ δ (travel d n + fee π W) (bill d A₀ n) ps.length := by
  cases ps with
  | nil => exact False.elim (c.ne rfl)
  | cons e ps =>
    obtain ⟨a,b⟩ := e
    have hs : a ∈ starts ((a,b)::ps) := by simp [starts]
    have hb : starts ((a,b)::ps) ⊆ W := by
      generalize ((a,b)::ps) = zs at c ⊢
      have p := c.paths
      clear * - p
      induction p with
      | nil => simp [starts]
      | @cons a b X Y u v ps walk _ ih =>
        rw [starts,List.map_cons,List.toFinset_cons,insert_subset_iff]
        exact ⟨mem_union_left _ (orient walk).start,ih.trans subset_union_right⟩
    obtain ⟨s,u,hu,hcost⟩ := c.tour
    obtain ⟨j,hj,hv⟩ := rooted_comparison m I h hd c.paths (hu.rotate (hb hs)) hs hb hi
    have he := distance_aux m I h hd c.paths
      (fun e he => hi (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)))
    have hm := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℚ) ((a,b)::ps).length)
    unfold travel at hm
    rw [← bill_all] at hm
    apply (attach_le hn hr hj b ps).trans
    unfold allowance
    rw [add_assoc (ρ * _)]
    gcongr ρ * ?_ + ?_
    · linarith [hcost A₀]
    · linarith

theorem basic_bound (hall : ∀ x, x ∈ cities) (hd : Split.Metric d)
    (hn : ∀ x, 0 ≤ π x) (hr : RootCorrect d ρ R) (hr1 : 1 ≤ ρ)
    (hδ : travel d m / (h+1 : ℚ) ≤ δ)
    (p : Paths (pairs V) ps W n) (hl : ps.length ≤ k)
    (hi : starts ps ⊆ I) (hb : travel d n ≤ (h+1 : ℚ)*δ) :
    score d π (basic cities d R h k π ps) ≤
      allowance ρ δ (travel d n + fee π W) (bill d A₀ n) ps.length := by
  have h0 := le_trans (div_nonneg (travel_nn hd m) (by positivity)) hδ
  induction k generalizing π ps W n with
  | zero =>
    simp at hl
    subst ps
    cases p
    have hf := mul_le_mul_of_nonneg_right hr1 (fee_nn hn ∅)
    simpa [basic,attach,score,emptyAnswer,allowance,travel,cost,counts,bill] using hf
  | succ k ih =>
    have he : score d π (basic cities d R h (k+1) π ps) ≤ score d π (attach R π ps) := by
      rw [basic]
      exact best_le _ _ _ (Or.inl rfl)
    by_cases hps : ps = []
    · subst ps
      cases p
      apply he.trans
      have hf := mul_le_mul_of_nonneg_right hr1 (fee_nn hn ∅)
      simpa [attach,score,emptyAnswer,allowance,travel,cost,counts,bill] using hf
    rcases cluster_split hd h0 p hps h hb with c|⟨qs,X,u,rs,Y,v,C,r,pe,q,t,rfl,rfl,hq,ht,hc,hx,hy⟩
    · exact he.trans (cluster_le hd hn hr (by linarith) c hi hδ)
    have hp := pe.length_eq
    rw [List.length_append] at hp
    have hp' : starts qs ∪ starts rs ⊆ I := by
      have e : starts ps = starts (qs ++ rs) := by
        ext x
        exact List.mem_toFinset.trans ((pe.map Prod.fst).mem_iff.trans List.mem_toFinset.symm)
      rw [e,starts,List.map_append,List.toFinset_append] at hi
      exact hi
    rw [travel_add] at hb
    have lq : 0 < qs.length := List.length_pos_iff.mpr hq
    have lt : 0 < rs.length := List.length_pos_iff.mpr ht
    have leq := ih (restrict_nn hn (region d C r)) q (by omega)
      (subset_union_left.trans hp') (by linarith [travel_nn hd v])
    have let' := ih (restrict_nn hn (region d C r)ᶜ) t (by omega)
      (subset_union_right.trans hp') (by linarith [travel_nn hd u])
    apply (split_le (R := R) (k := k) hall hn pe hc r).trans
    apply (add_le_add leq let').trans_eq
    rw [travel_add,fee_partition hx hy,bill_add,hp]
    unfold allowance
    push_cast
    ring

end PCTSP.RoutingReduction
