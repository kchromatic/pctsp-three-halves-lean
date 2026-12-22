module

public import PCTSP.CompactTwinsV6
public import PCTSP.ExecutableLoopV6

@[expose] public section

/-!
A compact **linear domination** oracle is sufficient for the discounted-join
direction. This module transfers correctness of an externally supplied join;
it does not assert a Turing-machine implementation of the oracle.

The parity projection is a finite scan: retain each original edge iff an
odd number of its four twin copies were selected. This avoids an additional
odd-cut-cover pruning problem. The subsequent laminar lifting and final
cycle cancellation are still certified as existence theorems.
-/
namespace PCTSP.Twins
open Finset Model
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {g : Graph V E} {T R : Finset V} {x c : E → ℚ}

omit [Fintype V] in
lemma toll_from_join (hx : EJ.Feas g T x) (hb : ∀ v ∈ R, mass x (g.cut {v}) = 1)
    (ht : R ⊆ T) (hc : ∀ e, 0 ≤ c e) {J : Finset E}
    (join : Join g T J)
    (hj : cost (marked g R (cost c x + 1) c) (ind J) ≤
      cost (marked g R (cost c x + 1) c) x) :
    cost c (ind J) ≤ cost c x ∧ ∀ v ∈ R, mass (ind J) (g.cut {v}) = 1 := by
  let M := cost c x + 1
  have hn : 0 ≤ cost c x := sum_nonneg fun e _ => mul_nonneg (hc e) (hx.1 e)
  have hm : 0 < M := by unfold M; linarith
  change cost (marked g R M c) (ind J) ≤ cost (marked g R M c) x at hj
  rw [total,total] at hj
  have he (v) (hv : v ∈ R) : 1 ≤ (J ∩ g.cut {v}).card := by
    have h := join {v}
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr (ht hv)),card_singleton] at h
    omega
  have ht' : tot g R x ≤ tot g R (ind J) := by
    apply sum_le_sum
    intro v hv
    rw [hb v hv,mass_ind]
    exact_mod_cast he v hv
  have hn' : 0 ≤ cost c (ind J) := by
    rw [cost_ind]; exact sum_nonneg fun e _ => hc e
  refine ⟨by linarith [mul_le_mul_of_nonneg_left ht' hm.le],?_⟩
  intro v hv
  by_contra hne
  rw [mass_ind] at hne
  have hne' : (J ∩ g.cut {v}).card ≠ 1 := by exact_mod_cast hne
  have hd : (1:ℚ) ≤ mass (ind J) (g.cut {v}) - mass x (g.cut {v}) := by
    rw [le_sub_iff_add_le,hb v hv,mass_ind]
    have := he v hv
    exact_mod_cast (show 1+1 ≤ (J ∩ g.cut {v}).card by omega)
  have hd' : 1 ≤ tot g R (ind J) - tot g R x := by
    unfold tot
    rw [← sum_sub_distrib]
    apply hd.trans
    apply single_le_sum (a := v) _ hv
    intro i hi
    rw [sub_nonneg,hb i hi,mass_ind]
    exact_mod_cast he _ hi
  have bound : cost c x < M := by unfold M; linarith
  linarith only [hj,hn',bound,mul_le_mul_of_nonneg_left hd' hm.le]

/-- Compute the number of copies of an original edge selected in a twin join. -/
def multiplicity (J : Finset (Edge V E)) (e : E) : ℕ :=
  ∑ i : Bool × Bool, if Sum.inl (e,i) ∈ J then 1 else 0

def projectParity (J : Finset (Edge V E)) : Finset E :=
  univ.filter (fun e => multiplicity J e % 2 = 1)

omit [Fintype V] [Fintype E] in
lemma project_ind_nat (J : Finset (Edge V E)) (e : E) :
    project (ind J) e = (multiplicity J e : ℚ) := by
  simp [project,multiplicity,ind]

omit [Fintype V] in
lemma projectParity_ind (J : Finset (Edge V E)) (e : E) :
    ind (projectParity J) e = (multiplicity J e % 2 : ℕ) := by
  have h := Nat.mod_lt (multiplicity J e) (by decide : 2 > 0)
  by_cases hh : multiplicity J e % 2 = 1
  · simp [projectParity,ind,hh]
  · have hh' : multiplicity J e % 2 = 0 := by omega
    simp [projectParity,ind,hh']

omit [Fintype V] in
lemma parity_le (J : Finset (Edge V E)) (e : E) :
    ind (projectParity J) e ≤ project (ind J) e := by
  rw [projectParity_ind,project_ind_nat]
  exact_mod_cast Nat.mod_le (multiplicity J e) 2

omit [Fintype V] in
lemma parity_card (J : Finset (Edge V E)) (D : Finset E) :
    ((projectParity J) ∩ D).card % 2 = (∑ e ∈ D, multiplicity J e) % 2 := by
  have h1 : (((projectParity J) ∩ D).card : ℚ) =
      ∑ e ∈ D, (multiplicity J e % 2 : ℕ) := by
    rw [← mass_ind, Nat.cast_sum]
    unfold mass
    exact sum_congr rfl fun e _ => projectParity_ind J e
  have h2 : ((projectParity J) ∩ D).card = ∑ e ∈ D, multiplicity J e % 2 := by
    exact_mod_cast h1
  rw [h2]
  clear h1 h2
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,Nat.add_mod,Nat.add_mod (multiplicity J a),Nat.mod_mod,← ih]

theorem projectParity_join (hd : Disjoint T R)
    {J : Finset (Edge V E)} (hj : Join (graph g R) (terms T R) J) :
    Join g T (projectParity J) := by
  intro S
  rw [parity_card]
  have hcount : (∑ e ∈ g.cut S, multiplicity J e) =
      (J ∩ (graph g R).cut (both S)).card := by
    have h : (∑ e ∈ g.cut S, (multiplicity J e : ℚ)) =
        ((J ∩ (graph g R).cut (both S)).card : ℚ) := by
      simp only [← project_ind_nat]
      change mass (project (ind J)) (g.cut S) = _
      rw [project_mass,mass_ind]
    exact_mod_cast h
  rw [hcount,hj]
  have h := odd_both hd S
  unfold oddCut at h
  simp only [Nat.odd_iff] at h
  have h1 := Nat.mod_lt ((terms T R ∩ both S).card) (by decide : 2 > 0)
  have h2 := Nat.mod_lt ((T ∩ S).card) (by decide : 2 > 0)
  omega

end PCTSP.Twins

namespace PCTSP.Twins
open Finset Model
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {g : Graph V E} {T R : Finset V} {x c : E → ℚ}

/-- The auxiliary linear objective can be computed without any optimum
value: the surcharge is one plus the cost of the available split vector. -/
def splitMarked (g : Graph V E) (R : Finset V) (x c : E → ℚ) :
    Edge V E → ℚ :=
  marked (graph g R) (R ×ˢ (univ : Finset Bool))
    (cost (base V c) (split g R x) + 1) (base V c)

theorem splitMarked_nonneg (hx : EJ.Feas g T x)
    (hb : ∀ v ∈ R, mass x (g.cut {v}) ≤ 2) (hd : Disjoint T R)
    (hc : ∀ e, 0 ≤ c e) : ∀ e, 0 ≤ splitMarked g R x c e := by
  have hn := (feasible hx hb hd).1
  have hbase : ∀ e, 0 ≤ base V c e := by rintro (a|a); exact hc _; exact le_rfl
  have hsum : 0 ≤ cost (base V c) (split g R x) :=
    sum_nonneg fun e _ => mul_nonneg (hbase e) (hn e)
  intro e
  unfold splitMarked marked
  refine add_nonneg (hbase e) (sum_nonneg fun v _ => ?_)
  split
  · linarith
  · exact le_rfl

/-- Surcharge and parity cancellation certify every inexpensive integral
twin join, not just an optimal weighted perfect matching. -/
theorem capped_from_ambient (hx : EJ.Feas g T x)
    (hb : ∀ v ∈ R, mass x (g.cut {v}) ≤ 2) (hd : Disjoint T R)
    (hc : ∀ e, 0 ≤ c e) {I : Finset (Edge V E)}
    (hi : Join (graph g R) (terms T R) I)
    (hcost : cost (splitMarked g R x c) (ind I) ≤
      cost (splitMarked g R x c) (split g R x)) :
    Join g T (projectParity I) ∧ cost c (ind (projectParity I)) ≤ cost c x ∧
      ∀ v ∈ R, (projectParity I ∩ g.cut {v}).card ≤ 2 := by
  let W := R ×ˢ (univ : Finset Bool)
  have htoll := toll_from_join (feasible hx hb hd) (R := W)
    (by rintro ⟨v,j⟩ hv; exact one g x v (mem_product.mp hv).1 j)
    (show W ⊆ terms T R from subset_union_right)
    (show ∀ e, 0 ≤ base V c e by rintro (a|a); exact hc _; exact le_rfl)
    hi hcost
  obtain ⟨hcheap,hw⟩ := htoll
  refine ⟨projectParity_join hd hi,?_,?_⟩
  · apply le_trans _ (hcheap.trans (cost_split g R hx.1 hc))
    rw [← project_cost]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (parity_le I e) (hc e)
  intro v hv
  have hq : mass (ind (projectParity I)) (g.cut {v}) ≤ 2 := by
    apply le_trans (sum_le_sum (s := g.cut {v}) (fun e _ => parity_le I e))
    change mass (project (ind I)) (g.cut {v}) ≤ _
    rw [project_mass g R]
    apply le_trans (degree _ _ (by intro e; unfold ind; split <;> norm_num) _)
    rw [hw (v,false) (mem_product.mpr ⟨hv,mem_univ _⟩),
        hw (v,true) (mem_product.mpr ⟨hv,mem_univ _⟩)]
    norm_num
  rw [mass_ind] at hq
  exact_mod_cast hq

end PCTSP.Twins

namespace PCTSP.CompactTwins
open Finset Model
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Compact fractional vector, explicitly a restriction to live edges. -/
def splitVector (g : Graph V E) (B : Finset (Finset V)) (z : E → ℚ)
    (e : ↥(liveEdges (E := E) B)) : ℚ :=
  Twins.split (TwinStep.contract g B) B z e.val

/-- Compact surcharge objective. -/
def markedCost (g : Graph V E) (B : Finset (Finset V)) (z c : E → ℚ)
    (e : ↥(liveEdges (E := E) B)) : ℚ :=
  Twins.splitMarked (TwinStep.contract g B) B z c e.val

/-- Explicit decoding of compact output to the original edge labels. -/
def decoded (B : Finset (Finset V)) (I : Finset (↥(liveEdges (E := E) B))) :
    Finset E :=
  Twins.projectParity (I.image Subtype.val)

/-- An oracle needs only return a parity join costing at most the supplied
fractional vector. It need not find either an optimum or a matching. -/
def LinearRule (g : Graph V E)
    (pick : (B : Finset (Finset V)) → Finset V → (E → ℚ) → (E → ℚ) →
      Finset (↥(liveEdges (E := E) B))) : Prop :=
  ∀ B Y z c, Contraction.Blocks B → (∀ C ∈ B, Disjoint Y C) →
    EJ.Feas g Y z → (∀ C ∈ B, mass z (g.cut C) ≤ 2) → (∀ e, 0 ≤ c e) →
    Join (graph g B) (Compact.terminals (livePorts B) (Twins.terms (TwinStep.tags Y) B))
      (pick B Y z c) ∧
    cost (markedCost g B z c) (ind (pick B Y z c)) ≤
      cost (markedCost g B z c) (splitVector g B z)

theorem markedCost_nonneg (g : Graph V E) (B : Finset (Finset V)) (Y : Finset V)
    (z c : E → ℚ) (hb : Contraction.Blocks B) (ht : ∀ C ∈ B, Disjoint Y C)
    (hz : EJ.Feas g Y z) (hcap : ∀ C ∈ B, mass z (g.cut C) ≤ 2)
    (hc : ∀ e, 0 ≤ c e) : ∀ e, 0 ≤ markedCost g B z c e := by
  have cap : ∀ C ∈ B, mass z ((TwinStep.contract g B).cut {C}) ≤ 2 := by
    intro C hC
    rw [TwinStep.pull_cut,TwinStep.pull_block hb hC]
    exact hcap C hC
  exact fun e => Twins.splitMarked_nonneg (TwinStep.pull_feas ht hz)
    cap (TwinStep.tags_disjoint ht) hc e.val

/-- The actual compact linear-domination oracle output decodes to a
degree-capped join in the contracted graph. -/
theorem capped_from_compact (g : Graph V E) (B : Finset (Finset V)) (Y : Finset V)
    (z c : E → ℚ) (hb : Contraction.Blocks B) (ht : ∀ C ∈ B, Disjoint Y C)
    (hz : EJ.Feas g Y z) (hcap : ∀ C ∈ B, mass z (g.cut C) ≤ 2)
    (hc : ∀ e, 0 ≤ c e) {I : Finset (↥(liveEdges (E := E) B))}
    (hi : Join (graph g B) (Compact.terminals (livePorts B)
      (Twins.terms (TwinStep.tags Y) B)) I)
    (hcost : cost (markedCost g B z c) (ind I) ≤
      cost (markedCost g B z c) (splitVector g B z)) :
    Join (TwinStep.contract g B) (TwinStep.tags Y) (decoded B I) ∧
      cost c (ind (decoded B I)) ≤ cost c z ∧
      ∀ C ∈ B, (decoded B I ∩ (TwinStep.contract g B).cut {C}).card ≤ 2 := by
  let d := Twins.splitMarked (TwinStep.contract g B) B z c
  obtain ⟨hj,he⟩ := lift_compact_join g B Y d ht hi
  have hs := Compact.cost_restrict d _ (split_supported g B z)
  have hf : cost d (ind (I.image Subtype.val)) ≤
      cost d (Twins.split (TwinStep.contract g B) B z) := by
    rw [he, ← hs]
    exact hcost
  have cap : ∀ C ∈ B, mass z ((TwinStep.contract g B).cut {C}) ≤ 2 := by
    intro C hC
    rw [TwinStep.pull_cut,TwinStep.pull_block hb hC]
    exact hcap C hC
  exact Twins.capped_from_ambient (TwinStep.pull_feas ht hz)
    cap (TwinStep.tags_disjoint ht) hc hj hf

end PCTSP.CompactTwins

namespace PCTSP.CompactDirections
open Finset Model Interpolation TwinStep DiscountedV6
open Contraction (FreeInterior Blocks)
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
    {l z : E → ℚ} {w : Finset V → ℚ}

/-- Existential restoration remains covered by the existing lift theorem;
the only optimization subroutine used in producing the contracted join
is the supplied compact linear domination rule. -/
theorem canonical_from_linear
    {pick : (B : Finset (Finset V)) → Finset V → (E → ℚ) → (E → ℚ) →
      Finset (↥(CompactTwins.liveEdges (E := E) B))}
    (hpick : CompactTwins.LinearRule g pick)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) (hz : admissible g T z) :
    ∃ J, direction g T l U (canonicalHeavy g U z) w z J ∧ Minimal g T J := by
  let L := low g U z
  let B := tops L
  let H := U.filter fun C => ¬ ∃ A ∈ B, C ⊆ A
  let b := tariff g l H w
  change ∃ J, direction g T l U H w z J ∧ Minimal g T J
  have lu : L ⊆ U := filter_subset _ _
  have bl : B ⊆ L := filter_subset _ _
  have bu := bl.trans lu
  have hu : H ⊆ U := filter_subset _ _
  have hh : ∀ D ∈ H, ∀ A ∈ B, ¬ D ⊆ A :=
    fun D hD A hA h => (mem_filter.mp hD).2 ⟨A,hA,h⟩
  have cover : ∀ C ∈ U \ H, ∃ A ∈ B, C ⊆ A := by
    intro C hc
    obtain ⟨a,n⟩ := mem_sdiff.mp hc
    by_contra hn
    exact n (mem_filter.mpr ⟨a,hn⟩)
  have bu' : B ⊆ U \ H := fun A ha =>
    mem_sdiff.mpr ⟨bu ha,fun h => hh A h A ha (Subset.refl _)⟩
  have hB : Blocks B := tops_disjoint (fun A hA C hC => lam A (lu hA) C (lu hC))
  have bt : ∀ A ∈ B, Disjoint T A := fun A h => ht _ (bu h)
  have hb : ∀ e, 0 ≤ b e := tariff_nonneg hu hl hw
  have hz' : EJ.Feas g T z := ⟨fun e => (hz.1 e).1,hz.2⟩
  have cap : ∀ A ∈ B, mass z (g.cut A) ≤ 2 := fun A ha =>
    (mem_filter.mp (bl ha)).2
  obtain ⟨hjoin,hcheap⟩ := hpick B T z b hB bt hz' cap hb
  obtain ⟨hQ,hcost,hdeg⟩ :=
    CompactTwins.capped_from_compact g B T z b hB bt hz' cap hb hjoin hcheap
  have free : FreeInterior g (U \ H) b := tariff_free lam hf bu hu hh cover
  have lift := Contraction.lift_of_free
    (fun A hA C hC => lam A (mem_sdiff.mp hA).1 C (mem_sdiff.mp hC).1) free
  obtain ⟨G,hG,hG',hinside⟩ := restore hB bu'
    (fun A ha => ht A (mem_sdiff.mp ha).1) hb lift hQ hdeg
  have dir : direction g T l U H w z G := by
    refine ⟨hG,hu,?_,?_,hG'.trans hcost⟩
    · intro C hc
      exact lt_of_not_ge fun h => (mem_filter.mp hc).2 (covered (U := L)
        (mem_filter.mpr ⟨hu hc,h⟩))
    · intro C hc hn
      have hu' := mem_sdiff.mpr ⟨hc,hn⟩
      obtain ⟨A,hA,hCA⟩ := cover C hu'
      exact hinside A hA C hu' hCA
  exact prune_direction hl hw dir

end PCTSP.CompactDirections

namespace PCTSP.CompactDirections
open Finset Model Interpolation TwinStep DiscountedV6
open Contraction (FreeInterior Blocks)
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {T : Finset V} {U : Finset (Finset V)}
    {l z : E → ℚ} {w : Finset V → ℚ}

/-- Explicit interface for a deterministic implementation of laminar
lifting. The v6 existence theorem supplies its mathematical contract,
but not a polynomial-time implementation. -/
def RestoreRule (g : Graph V E)
    (liftPick : Finset (Finset V) → Finset (Finset V) → Finset V →
      (E → ℚ) → Finset E → Finset E) : Prop :=
  ∀ B A Y c Q, Blocks B → B ⊆ A → (∀ C ∈ A, Disjoint Y C) →
    (∀ e, 0 ≤ c e) →
    (∀ D ∈ A, ∀ C ∈ A, D ⊆ C ∨ C ⊆ D ∨ Disjoint D C) →
    FreeInterior g A c →
    Join (contract g B) (tags Y) Q →
    (∀ C ∈ B, (Q ∩ (contract g B).cut {C}).card ≤ 2) →
    Join g Y (liftPick B A Y c Q) ∧
    cost c (ind (liftPick B A Y c Q)) ≤ cost c (ind Q) ∧
    ∀ C ∈ B, ∀ D ∈ A, D ⊆ C →
      mass (ind (liftPick B A Y c Q)) (g.cut D) ≤ 2

/-- Explicit interface for cycle cancellation. -/
def PruneRule (g : Graph V E) (Y : Finset V) (prunePick : Finset E → Finset E) : Prop :=
  ∀ J, Join g Y J → prunePick J ⊆ J ∧ Join g Y (prunePick J) ∧
    Minimal g Y (prunePick J)

/-- All oracle calls and decoding used in a single interpolation step. -/
def pickDirection (g : Graph V E) (T : Finset V) (l : E → ℚ)
    (U : Finset (Finset V)) (w : Finset V → ℚ)
    (linearPick : (B : Finset (Finset V)) → Finset V → (E → ℚ) → (E → ℚ) →
      Finset (↥(CompactTwins.liveEdges (E := E) B)))
    (liftPick : Finset (Finset V) → Finset (Finset V) → Finset V →
      (E → ℚ) → Finset E → Finset E)
    (prunePick : Finset E → Finset E)
    (z : E → ℚ) : Finset E :=
  let B := tops (low g U z)
  let H := canonicalHeavy g U z
  let b := tariff g l H w
  let Q := CompactTwins.decoded B (linearPick B T z b)
  prunePick (liftPick B (U \ H) T b Q)

/-- The three supplied routines, together with the explicit compact
construction and parity projection, yield the actual direction rule
consumed by ExecutableLoopV6.solve. -/
theorem pickDirection_spec
    {linearPick : (B : Finset (Finset V)) → Finset V → (E → ℚ) → (E → ℚ) →
      Finset (↥(CompactTwins.liveEdges (E := E) B))}
    {liftPick : Finset (Finset V) → Finset (Finset V) → Finset V →
      (E → ℚ) → Finset E → Finset E}
    {prunePick : Finset E → Finset E}
    (hpick : CompactTwins.LinearRule g linearPick)
    (hlift : RestoreRule g liftPick)
    (hprune : PruneRule g T prunePick)
    (lam : ∀ A ∈ U, ∀ C ∈ U, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (ht : ∀ A ∈ U, Disjoint T A) (hf : FreeInterior g U l)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ U, 0 ≤ w C) :
    ExecutableLoopV6.DirectionRule g T l U w
      (pickDirection g T l U w linearPick liftPick prunePick) := by
  intro z hz
  let L := low g U z
  let B := tops L
  let H := canonicalHeavy g U z
  let b := tariff g l H w
  let Q := CompactTwins.decoded B (linearPick B T z b)
  let G := liftPick B (U \ H) T b Q
  change direction g T l U H w z (prunePick G) ∧ Minimal g T (prunePick G)
  have lu : L ⊆ U := filter_subset _ _
  have bl : B ⊆ L := filter_subset _ _
  have bu := bl.trans lu
  have hu : H ⊆ U := filter_subset _ _
  have hh : ∀ D ∈ H, ∀ A ∈ B, ¬ D ⊆ A :=
    fun D hD A hA h => (mem_filter.mp hD).2 ⟨A,hA,h⟩
  have cover : ∀ C ∈ U \ H, ∃ A ∈ B, C ⊆ A := by
    intro C hc
    obtain ⟨a,n⟩ := mem_sdiff.mp hc
    by_contra hn
    exact n (mem_filter.mpr ⟨a,hn⟩)
  have bu' : B ⊆ U \ H := fun A ha =>
    mem_sdiff.mpr ⟨bu ha,fun h => hh A h A ha (Subset.refl _)⟩
  have hB : Blocks B := tops_disjoint (fun A hA C hC => lam A (lu hA) C (lu hC))
  have bt : ∀ A ∈ B, Disjoint T A := fun A h => ht _ (bu h)
  have hb : ∀ e, 0 ≤ b e := tariff_nonneg hu hl hw
  have hz' : EJ.Feas g T z := ⟨fun e => (hz.1 e).1,hz.2⟩
  have cap : ∀ A ∈ B, mass z (g.cut A) ≤ 2 := fun A ha =>
    (mem_filter.mp (bl ha)).2
  obtain ⟨hjoin,hcheap⟩ := hpick B T z b hB bt hz' cap hb
  obtain ⟨hQ,hcost,hdeg⟩ :=
    CompactTwins.capped_from_compact g B T z b hB bt hz' cap hb hjoin hcheap
  have free : FreeInterior g (U \ H) b := tariff_free lam hf bu hu hh cover
  have lam' : ∀ A ∈ U \ H, ∀ C ∈ U \ H, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C :=
    fun A hA C hC => lam A (mem_sdiff.mp hA).1 C (mem_sdiff.mp hC).1
  obtain ⟨hG,hG',hinside⟩ := hlift B (U \ H) T b Q hB bu'
    (fun A ha => ht A (mem_sdiff.mp ha).1) hb lam' free hQ hdeg
  obtain ⟨hsub,hj,hm⟩ := hprune G hG
  refine ⟨⟨hj,hu,?_,?_,?_⟩,hm⟩
  · intro C hc
    exact lt_of_not_ge fun h => (mem_filter.mp hc).2 (covered (U := L)
      (mem_filter.mpr ⟨hu hc,h⟩))
  · intro C hc hn
    have hu' := mem_sdiff.mpr ⟨hc,hn⟩
    obtain ⟨A,hA,hCA⟩ := cover C hu'
    apply le_trans _ (hinside A hA C hu' hCA)
    rw [mass_ind,mass_ind]
    exact_mod_cast card_le_card (inter_subset_inter hsub (Subset.refl (g.cut C)))
  · apply le_trans _ (hG'.trans hcost)
    rw [cost_ind,cost_ind]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hb e)

end PCTSP.CompactDirections
