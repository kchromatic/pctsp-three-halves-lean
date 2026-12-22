module

public import PCTSP.Optimize

@[expose] public section

/-!
# Recovery of a discounted minimum join by deletion tests (§5.2)

The algorithm only queries graphs containing the protected edge set D.
It returns the tested subgraphs along with the answer. A fundamental cut
for each protected edge supplies the completion rule directly: the edge
is needed precisely when the already chosen edges have the wrong parity
on its fundamental cut. This is equivalent to processing the tree from
the leaves upward.
-/
namespace PCTSP.Recovery
open Finset Model
variable {V E : Type} [DecidableEq E]

/-- One recursive call per tested label; the second component records
the actual subgraphs passed to the value oracle. -/
def scan (oracle : Finset E → ℚ) (target : ℚ) :
    Finset E → List E → Finset E × List (Finset E)
  | H, [] => (H, [])
  | H, e :: todo =>
    let test := H.erase e
    let next := if oracle test = target then test else H
    let answer := scan oracle target next todo
    (answer.1, test :: answer.2)

variable [DecidableEq V] [Fintype E]
  {g : Graph V E} {T : Finset V} {D H J : Finset E} {l : E → ℚ}
  {U : Finset (Finset V)} {d : Finset V → ℚ} {oracle : Finset E → ℚ}

/-- Each protected edge has a specified fundamental cut. -/
def Fundamental (g : Graph V E) (D : Finset E) (p : E → Finset V) : Prop :=
  ∀ e ∈ D, D ∩ g.cut (p e) = {e}

/-- A value oracle is only required to work on supports retaining D.
The input graph, terminals and objective are fixed; the support varies. -/
def ValueOracle (g : Graph V E) (T : Finset V) (l : E → ℚ) (U : Finset (Finset V))
    (d : Finset V → ℚ) (D : Finset E) (oracle : Finset E → ℚ) : Prop :=
  ∀ H, D ⊆ H → ∃ J ⊆ H, Join g T J ∧ score g l U d J = oracle H ∧
    ∀ K ⊆ H, Join g T K → oracle H ≤ score g l U d K

def complete (g : Graph V E) (T : Finset V) (D : Finset E) (p : E → Finset V)
    (H : Finset E) : Finset E :=
  let B := H \ D
  B ∪ D.filter fun e => (B ∩ g.cut (p e)).card % 2 ≠ (T ∩ p e).card % 2

def recover (g : Graph V E) (T : Finset V) (D : Finset E) (p : E → Finset V)
    (oracle : Finset E → ℚ) (order : List E) : Finset E × List (Finset E) :=
  let result := scan oracle (oracle univ) univ order
  (complete g T D p result.1, univ :: result.2)

/-- The fundamental cut rule recovers *any* completion, hence proves
uniqueness without choosing an optimal completion. -/
theorem complete_eq {p : E → Finset V} (hp : Fundamental g D p)
    (hj : Join g T J) (hsub : J ⊆ H) (hkeep : H \ D ⊆ J) :
    complete g T D p H = J := by
  let B := H \ D
  have outside : H \ D = J \ D := by
    exact Subset.antisymm (fun _ h => mem_sdiff.mpr ⟨hkeep h,(mem_sdiff.mp h).2⟩)
      fun _ h => mem_sdiff.mpr ⟨hsub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  ext e
  change e ∈ B ∪ D.filter _ ↔ _
  rw [mem_union,mem_filter]
  by_cases he : e ∈ D
  · have hl : e ∉ B := fun h => (mem_sdiff.mp h).2 he
    rw [or_iff_right hl, and_iff_right he, outside]
    have hcut : (J \ D) ∩ g.cut (p e) = (J ∩ g.cut (p e)).erase e := by
      ext f
      have hh := Finset.ext_iff.mp (hp e he) f
      rw [mem_inter,mem_singleton] at hh
      by_cases h : f ∈ g.cut (p e)
      · have : f ∈ D ↔ f = e := by simpa [h] using hh
        simp [h,this,and_comm]
      · simp [h]
    rw [hcut]
    have parity := hj (p e)
    have hx : e ∈ g.cut (p e) := (mem_inter.mp
      (show e ∈ D ∩ g.cut (p e) by rw [hp e he]; simp)).2
    by_cases h : e ∈ J
    · have h' := card_erase_add_one (mem_inter.mpr ⟨h,hx⟩)
      exact iff_of_true (by omega) h
    · rw [erase_eq_of_notMem (by simp [h]), parity]
      simp [h]
  · simp [he,B,outside]

private theorem oracle_eq (ho : ValueOracle g T l U d D oracle) (hd : D ⊆ H) :
    oracle H = oracle univ ↔ ∃ J ⊆ H, Best g T l U d J := by
  obtain ⟨J,hj,hjt,hval,hmin⟩ := ho H hd
  obtain ⟨K,_,hkt,hv,hall⟩ := ho univ (subset_univ _)
  constructor
  · intro h
    refine ⟨J,hj,hjt,fun A ha => ?_⟩
    rw [hval,h]
    exact hall A (subset_univ _) ha
  · rintro ⟨A,hA,hbest⟩
    exact le_antisymm ((hmin A hA hbest.1).trans ((hbest.2 K hkt).trans_eq hv))
      ((hall J (subset_univ _) hjt).trans_eq hval)

private theorem scan_spec (ho : ValueOracle g T l U d D oracle) (order : List E)
    (hout : ∀ e ∈ order, e ∉ D) (hd : D ⊆ H)
    (hbest : ∃ J ⊆ H, Best g T l U d J) :
    let r := scan oracle (oracle univ) H order
    r.1 ⊆ H ∧ D ⊆ r.1 ∧
    (∃ J ⊆ r.1, Best g T l U d J) ∧
    (∀ K ⊆ r.1, Best g T l U d K → ∀ e ∈ order, e ∈ r.1 → e ∈ K) ∧
    r.2.length = order.length ∧ (∀ X ∈ r.2, D ⊆ X) := by
  induction order generalizing H with
  | nil => exact ⟨Subset.refl _,hd,hbest,by simp,rfl,by simp [scan]⟩
  | cons e rest ih =>
    let next := if oracle (H.erase e) = oracle univ then H.erase e else H
    have hde : D ⊆ H.erase e := by
      intro f hf
      exact mem_erase.mpr ⟨fun h => hout e (by simp) (h ▸ hf),hd hf⟩
    have hn : next ⊆ H ∧ D ⊆ next ∧ (∃ J ⊆ next, Best g T l U d J) ∧
        ∀ K ⊆ next, Best g T l U d K → e ∈ next → e ∈ K := by
      unfold next
      split
      · rename_i h
        exact ⟨erase_subset _ _,hde,(oracle_eq ho hde).mp h,
          fun _ _ _ he => (notMem_erase _ _ he).elim⟩
      · rename_i h
        refine ⟨Subset.refl _,hd,hbest,?_⟩
        intro K hk hopt _
        by_contra he
        apply h ((oracle_eq ho hde).mpr ⟨K,?_,hopt⟩)
        intro f hf
        exact mem_erase.mpr ⟨fun h => he (h ▸ hf),hk hf⟩
    obtain ⟨hs,hd',hb,he⟩ := hn
    obtain ⟨hsub,hD,hb',hk,hl,hq⟩ := ih (fun f hf => hout f (List.mem_cons_of_mem _ hf)) hd' hb
    change (scan oracle _ next rest).1 ⊆ H ∧ _
    refine ⟨hsub.trans hs,hD,hb',?_,?_,?_⟩
    · intro K hK hopt f hf hf'
      rcases List.mem_cons.mp hf with h|h
      · subst f
        exact he K (hK.trans hsub) hopt (hsub hf')
      · exact hk K hK hopt f h hf'
    · exact congrArg Nat.succ hl
    · intro X hX
      rcases List.mem_cons.mp hX with h|h
      · exact h.symm ▸ hde
      · exact hq X h

/-- Correctness, inclusion minimality (and therefore acyclicity), and
the exact query count for any ordering of the non-protected labels. -/
theorem recover_spec {p : E → Finset V} (hp : Fundamental g D p)
    (ho : ValueOracle g T l U d D oracle) (hl : ∀ e, 0 ≤ l e)
    (hd : ∀ A ∈ U, 0 ≤ d A)
    (order : List E) (horder : ∀ e, e ∈ order ↔ e ∉ D) :
    let r := recover g T D p oracle order
    Best g T l U d r.1 ∧ Minimal g T r.1 ∧
    r.2.length = order.length + 1 ∧ (∀ X ∈ r.2, D ⊆ X) := by
  let r := scan oracle (oracle univ) univ order
  obtain ⟨_,_,⟨J,hJ,hbest⟩,hkeep,hlen,hqueries⟩ :=
    scan_spec ho order (fun e => (horder e).mp) (subset_univ D)
      ((oracle_eq ho (subset_univ D)).mp rfl)
  have heq (K : Finset E) (hk : K ⊆ r.1) (h : Best g T l U d K) :
      complete g T D p r.1 = K := by
    refine complete_eq hp h.1 hk ?_
    intro e he
    exact hkeep K hk h e ((horder e).mpr (mem_sdiff.mp he).2) (mem_sdiff.mp he).1
  change Best g T l U d (complete g T D p r.1) ∧ Minimal g T (complete g T D p r.1) ∧
    (univ :: r.2).length = _ ∧ (∀ X ∈ univ :: r.2, D ⊆ X)
  rw [heq J hJ hbest]
  refine ⟨hbest,?_,congrArg Nat.succ hlen,?_⟩
  · intro K hk hjoin
    have hbk : Best g T l U d K :=
      ⟨hjoin,fun A ha => (score_mono (g := g) hl hd hk).trans (hbest.2 A ha)⟩
    exact (heq K (hk.trans hJ) hbk).symm.trans (heq J hJ hbest)
  · intro X hX
    rcases List.mem_cons.mp hX with h|h
    · subst X
      exact subset_univ _
    · exact hqueries X h

/-- At most one test per edge, plus the initial unrestricted value
computation. Every tested graph contains the entire protected tree. -/
theorem recover_forest {p : E → Finset V} (hp : Fundamental g D p)
    (ho : ValueOracle g T l U d D oracle) (hl : ∀ e, 0 ≤ l e)
    (hd : ∀ A ∈ U, 0 ≤ d A) :
    let r := recover g T D p oracle (univ \ D).toList
    Best g T l U d r.1 ∧
    (∀ K ⊆ r.1, (∀ S, Even (K ∩ g.cut S).card) → K = ∅) ∧
    r.2.length ≤ Fintype.card E + 1 ∧ (∀ X ∈ r.2, D ⊆ X) := by
  obtain ⟨hb,hm,hl',hq⟩ := recover_spec hp ho hl hd (univ \ D).toList (by simp)
  exact ⟨hb,fun _ h => hm.acyclic hb.1 h,hl'.trans_le (by
    rw [length_toList]; exact Nat.add_le_add_right (card_le_univ _) _),hq⟩

end PCTSP.Recovery

