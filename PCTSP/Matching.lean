module

public import PCTSP.Trails
public import PCTSP.RecoverPrice

@[expose] public section

/-! # Reduction of the ordinary shortest join to perfect matching

A pairing is a list of disjoint ordered pairs whose endpoints are the
terminal set. Order is immaterial: each pair names an undirected edge
of the shortest-path closure. The expansion map adds the supported
shortest walks and cancels all even multiplicities.
-/
namespace PCTSP.Matching
open Finset Model Recovery
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
  {g : Graph V E} {T A W : Finset V} {H J : Finset E}
  {l : E → ℚ} {m n r : E → ℕ} {u v : V}
  {d : V → V → ℚ} {routes : V → V → E → ℕ}

inductive Pairing : Finset V → List (V × V) → Prop
  | nil : Pairing ∅ []
  | pair {u v : V} {T : Finset V} {xs : List (V × V)}
      (hu : u ∉ insert v T) (hv : v ∉ T) (rest : Pairing T xs) :
      Pairing (insert u (insert v T)) ((u,v) :: xs)

def weight (d : V → V → ℚ) : List (V × V) → ℚ
  | [] => 0
  | (u,v) :: xs => d u v + weight d xs

def expand (routes : V → V → E → ℕ) : List (V × V) → E → ℕ
  | [] => 0
  | (u,v) :: xs => routes u v + expand routes xs

def Shortest (g : Graph V E) (H : Finset E) (l : E → ℚ) (d : V → V → ℚ)
    (routes : V → V → E → ℕ) : Prop :=
  ∀ u v, (∃ W, Walk g u v W (routes u v)) ∧ Supported H (routes u v) ∧
    cost l (counts (routes u v)) = d u v ∧
    ∀ W m, Walk g u v W m → Supported H m → d u v ≤ cost l (counts m)

def Minimum (T : Finset V) (d : V → V → ℚ) (xs : List (V × V)) : Prop :=
  Pairing T xs ∧ ∀ ys, Pairing T ys → weight d xs ≤ weight d ys

omit [DecidableEq E] in
private theorem nonneg (hl : ∀ e, 0 ≤ l e) (m : E → ℕ) :
    0 ≤ cost l (counts m) := sum_nonneg fun e _ => mul_nonneg (hl e) (Nat.cast_nonneg _)

omit [DecidableEq E] in
private theorem added (l : E → ℚ) (n r : E → ℕ) :
    cost l (counts (n + r)) = cost l (counts n) + cost l (counts r) := by
  simp [cost,counts,mul_add,sum_add_distrib]

omit [DecidableEq E] [Fintype E] in
private theorem pieces (h : Supported H (n + r)) :
    Supported H n ∧ Supported H r :=
  ⟨fun e he => h e (he.trans_le (Nat.le_add_right _ _)),
   fun e he => h e (he.trans_le (Nat.le_add_left _ _))⟩

omit [DecidableEq E] [Fintype E] in
private theorem combine (hn : Supported H n) (hr : Supported H r) : Supported H (n + r) := by
  intro e he
  rw [Pi.add_apply] at he
  by_cases h : 0 < n e
  · exact hn e h
  · exact hr e (by omega)

/-- From a pairing, take the indicated shortest walks. -/
theorem expand_valid (h : Shortest g H l d routes) {xs : List (V × V)} (hx : Pairing T xs) :
    Supported H (expand routes xs) ∧ Parity g T (expand routes xs) ∧
      cost l (counts (expand routes xs)) = weight d xs := by
  induction hx with
  | nil =>
    exact ⟨by simp [expand,Supported],by simp [expand,Parity],by simp [expand,counts,cost,weight]⟩
  | @pair u v T xs hu hv _ ih =>
    obtain ⟨⟨W,w⟩,hs,he,_⟩ := h u v
    rw [expand,weight,added,he,ih.2.2]
    exact ⟨combine hs ih.1,(pair_walk w hu hv).mpr ih.2.1,rfl⟩

/-- Decompose enough of the multigraph to pair all terminals. The
discarded part has nonnegative cost. -/
theorem extract (hl : ∀ e, 0 ≤ l e) (h : Shortest g H l d routes)
    (hp : Parity g T m) (hs : Supported H m) :
    ∃ xs, Pairing T xs ∧ weight d xs ≤ cost l (counts m) := by
  induction T using Finset.strongInductionOn generalizing m with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with hT | ⟨u,hu⟩
    · subst T
      exact ⟨[],Pairing.nil,nonneg hl m⟩
    have hu' := notMem_erase u T
    have hp' : Parity g (insert u (T.erase u)) m := by rw [insert_erase hu]; exact hp
    obtain ⟨v,hv,W,n,r,w,hpar,hm⟩ := peel hu' hp'
    subst m
    obtain ⟨hn,hr⟩ := pieces hs
    have hlt : (T.erase u).erase v ⊂ T :=
      Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hu)
    obtain ⟨xs,hx,hw⟩ := ih _ hlt hpar hr
    refine ⟨(u,v) :: xs,?_,?_⟩
    · have hnot : u ∉ insert v ((T.erase u).erase v) := by rw [insert_erase hv]; exact hu'
      have hpair := Pairing.pair hnot (notMem_erase v (T.erase u)) hx
      rw [insert_erase hv,insert_erase hu] at hpair
      exact hpair
    · rw [weight,added]
      exact add_le_add ((h u v).2.2.2 W n w hn) hw

/-- Convert the re-expanded solution to a set of edge labels. -/
def solution (routes : V → V → E → ℕ) (xs : List (V × V)) := cancel (expand routes xs)

/-- An optimal matching expands to an optimal supported join, with no
cost loss in either direction. -/
theorem optimal (hl : ∀ e, 0 ≤ l e) (h : Shortest g H l d routes)
    {xs : List (V × V)} (hx : Minimum T d xs) :
    let J := solution routes xs
    J ⊆ H ∧ Join g T J ∧ cost l (ind J) = weight d xs ∧
      ∀ K ⊆ H, Join g T K → cost l (ind J) ≤ cost l (ind K) := by
  obtain ⟨hs,hp,he⟩ := expand_valid h hx.1
  have lower (K : Finset E) (hK : K ⊆ H) (hk : Join g T K) :
      weight d xs ≤ cost l (ind K) := by
    obtain ⟨ys,hy,hw⟩ := extract hl h (bits_parity hk) (bits_support hK)
    rw [bits_ind] at hw
    exact (hx.2 ys hy).trans hw
  have hup : cost l (ind (solution routes xs)) ≤ weight d xs := (cancel_le hl _).trans_eq he
  exact ⟨cancel_subset hs,cancel_join hp,
    le_antisymm hup (lower _ (cancel_subset hs) (cancel_join hp)),
    fun K hK hk => hup.trans (lower K hK hk)⟩

/- Only supported paths are used. Shortest walks are attained even if
there are zero-length cycles: a cheapest two-terminal join is enough. -/
variable [Fintype V]

private theorem min_support (hs : Spans g H) (he : Even T.card) (l : E → ℚ) :
    ∃ J ⊆ H, Join g T J ∧ ∀ K ⊆ H, Join g T K → cost l (ind J) ≤ cost l (ind K) := by
  classical
  have hc : EJ.Covers g T H := by
    intro S h
    apply hs
    · by_contra hn
      simp [oddCut,not_nonempty_iff_eq_empty.mp hn] at h
    · intro h'
      subst S
      exact (Nat.not_odd_iff_even.mpr he) (by simpa [oddCut] using h)
  obtain ⟨K,hK,hk⟩ := EJ.prune hc
  let F := H.powerset.filter (Join g T)
  obtain ⟨J,hJ,hmin⟩ := F.exists_min_image (fun I => cost l (ind I))
    ⟨K,mem_filter.mpr ⟨mem_powerset.mpr hK,hk⟩⟩
  exact ⟨J, mem_powerset.mp (mem_filter.mp hJ).1, (mem_filter.mp hJ).2,
    fun I hi h => hmin I (mem_filter.mpr ⟨mem_powerset.mpr hi,h⟩)⟩

private theorem shortest_for (hs : Spans g H) (hl : ∀ e, 0 ≤ l e) (u v : V) :
    ∃ n : E → ℕ, (∃ W, Walk g u v W n) ∧ Supported H n ∧
      ∀ W m, Walk g u v W m → Supported H m → cost l (counts n) ≤ cost l (counts m) := by
  by_cases h : u = v
  · subst v
    exact ⟨0,⟨_,Walk.stay u⟩,by simp [Supported],fun _ m _ _ =>
      by simpa [cost,counts] using nonneg hl m⟩
  have he : Even ({u,v} : Finset V).card := by simp [h]
  obtain ⟨J,hJ,hj,hmin⟩ := min_support hs he l
  obtain ⟨a,ha,W,n,r,w,_,hm⟩ := peel (T := {v}) (by simp [h]) (bits_parity hj)
  obtain rfl := mem_singleton.mp ha
  have hb := bits_support hJ
  rw [hm] at hb
  refine ⟨n,⟨W,w⟩,(pieces hb).1,?_⟩
  intro W' m wm hsup
  have hp : Parity g {u,a} (m + 0) :=
    (pair_walk wm (by simp [h]) (notMem_empty a)).mpr (by simp [Parity])
  rw [add_zero] at hp
  have hle := (hmin _ (cancel_subset hsup) (cancel_join hp)).trans (cancel_le hl m)
  rw [← bits_ind,hm,added] at hle
  exact (le_add_of_nonneg_right (nonneg hl r)).trans hle

theorem shortest_exists (hs : Spans g H) (hl : ∀ e, 0 ≤ l e) :
    ∃ d routes, Shortest g H l d routes := by
  choose routes hwalk hsupp hmin using shortest_for hs hl
  exact ⟨fun u v => cost l (counts (routes u v)),routes,
    fun u v => ⟨hwalk u v,hsupp u v,rfl,hmin u v⟩⟩

theorem minimum_exists (hs : Spans g H) (he : Even T.card) (hl : ∀ e, 0 ≤ l e)
    (h : Shortest g H l d routes) : ∃ xs, Minimum T d xs := by
  obtain ⟨J,hJ,hj,hmin⟩ := min_support hs he l
  obtain ⟨xs,hx,hw⟩ := extract hl h (bits_parity hj) (bits_support hJ)
  rw [bits_ind] at hw
  refine ⟨xs,hx,?_⟩
  intro ys hy
  obtain ⟨hs',hp,hcost⟩ := expand_valid h hy
  exact hw.trans ((hmin _ (cancel_subset hs') (cancel_join hp)).trans
    ((cancel_le hl _).trans_eq hcost))

omit [Fintype V] in
/-- An optimal pairing for the shortest-path lengths gives the separating
join. If the inequality fails, its expanded edge set is the witness. -/
theorem match_separation {U : Finset (Finset V)} {c : E → ℚ} {p fees : Finset V → ℚ}
    {ξ : ℚ} {xs : List (V × V)}
    (ht : ∀ A ∈ U, Disjoint T A) (hc : ∀ e, 0 ≤ c e)
    (hp : Pricing.box U (fun A => 2 * fees A) p)
    (h : Shortest g H (reprice g c U p) d routes) (hx : Minimum T d xs) :
    PriceFeasible g T c U fees H ξ p ↔ ξ + ∑ A ∈ U, p A ≤ weight d xs := by
  obtain ⟨hs,hj,he,hmin⟩ := optimal (reprice_nonneg hc hp) h hx
  let j : JoinSpace g T := ⟨solution routes xs,hj⟩
  rw [← he]
  exact separation ht hp j hs (fun x hx' => hmin x.val hx' x.property)

end PCTSP.Matching
