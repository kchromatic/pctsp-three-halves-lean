module

public import PCTSP.GrowthCountV8

public section
set_option maxRecDepth 8192

/-! Counted operations on retained histories and rooted pruning. -/
namespace PCTSP.ExecutableGrowthV8.Counted
open Finset Scan ExecutableSupplementV7
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {g : Graph V E} {R : Finset V}

/-- Each inspected frozen-set record and each removal operation is counted.
Tests of a record and finite-set operations are treated as primitives. -/
structure PruneWork (g : Graph V E) (W R : Finset V) (D : Finset E)
    (frozen : Finset V → Prop) (candidates : List (Finset V)) where
  K : Finset V
  B : Finset E
  valid : Pruned g W R D frozen K B
  steps : ℕ
  bound : steps ≤ (W.card+1)*(2*candidates.length+2)

@[expose] def pruneCounted {W : Finset V} {D : Finset E}
    (frozen : Finset V → Prop) [DecidablePred frozen] (candidates : List (Finset V))
    (covers : ∀ S, frozen S → S ∈ candidates) (hR : R ⊆ W) (h : Rooted g W R D) :
    PruneWork g W R D frozen candidates := by
  let bad (S : Finset V) := decide (frozen S ∧ Disjoint S R ∧ ¬ Disjoint S W ∧ (D ∩ g.cut S).card ≤ 1)
  let res := findRows (fun S => ⟨bad S,1⟩) candidates
  have hval : res.val = candidates.find? bad := findRows_val _ _
  have hcount : res.steps ≤ 2*candidates.length := by
    simpa [res,Nat.mul_comm] using findRows_bound (fun S => ⟨bad S,1⟩) candidates 1 (by simp)
  match chosen : res.val with
  | none =>
    have answer := hval.symm.trans chosen
    have done (S : Finset V) (hs : frozen S) (hr : Disjoint S R) (hw : ¬ Disjoint S W) :
        2 ≤ (D ∩ g.cut S).card := by
      have hn := List.find?_eq_none.mp answer S (covers S hs)
      by_contra hle
      have hle' : (D ∩ g.cut S).card ≤ 1 := by omega
      have hb : bad S = true := by simp [bad,hs,hr,hw,hle']
      simp [hb] at hn
    exact ⟨W,D,⟨hR, Subset.refl _, Subset.refl _, h,
      fun _ _ _ F hF hroot => ⟨F,Subset.refl _,hF,hroot⟩,done,
      fun _ hv hn => False.elim (hn hv)⟩,res.steps,
      hcount.trans (by have := Nat.mul_le_mul_right (2*candidates.length+2) (show 1 ≤ W.card+1 by omega); omega)⟩
  | some S =>
    have answer := hval.symm.trans chosen
    have cert : frozen S ∧ Disjoint S R ∧ ¬ Disjoint S W ∧ (D ∩ g.cut S).card ≤ 1 := by
      have hb := List.find?_some answer
      simpa [bad] using hb
    have hs := cert.1
    have hr := cert.2.1
    have hw := cert.2.2.1
    have hone := cert.2.2.2
    have hR' : R ⊆ W \ S := fun v hv =>
      mem_sdiff.mpr ⟨hR hv,fun hm => disjoint_left.mp hr hm hv⟩
    have smaller : (W \ S).card < W.card := by
      obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp hw
      exact card_lt_card ⟨sdiff_subset, fun hsub => (mem_sdiff.mp (hsub hw)).2 hv⟩
    let o := pruneCounted frozen candidates covers hR' (h.erase hr hone)
    let K := o.K
    let B := o.B
    have p := o.valid
    have bound : res.steps + 2 + o.steps ≤ (W.card+1)*(2*candidates.length+2) := by
      have hh := o.bound
      have hsm : (W \ S).card+1 ≤ W.card := Nat.succ_le_of_lt smaller
      have hq := hh.trans (Nat.mul_le_mul_right _ hsm)
      calc
        res.steps+2+o.steps ≤ (2*candidates.length+2)+W.card*(2*candidates.length+2) :=
          Nat.add_le_add (Nat.add_le_add_right hcount 2) hq
        _ = (W.card+1)*(2*candidates.length+2) := by ring
    refine ⟨K,B,⟨p.marks,Subset.trans p.sub sdiff_subset, Subset.trans p.edges (keep_sub _ _ _),
      p.rooted,?_,p.boundary,?_⟩,res.steps+2+o.steps,bound⟩
    · intro R' hrk hrr F hF hroot
      have hs' : Disjoint S R' := by
        refine disjoint_left.mpr fun v hvs hvr => ?_
        exact (mem_sdiff.mp (p.sub (hrk hvr))).2 hvs
      have hcard : (F ∩ g.cut S).card ≤ 1 :=
        (card_le_card (inter_subset_inter hF (Subset.refl _))).trans hone
      obtain ⟨B',hb,hb',hroot'⟩ :=
        p.restr _ hrk hrr _ (keep_mono _ _ hF) (hroot.erase hs' hcard)
      exact ⟨B',Subset.trans hb (keep_sub _ _ _),hb',hroot'⟩
    · intro v hv hn
      by_cases hvs : v ∈ S
      · exact ⟨S,hs,hr,hvs,disjoint_left.mpr fun u hu hk => (mem_sdiff.mp (p.sub hk)).2 hu⟩
      · exact p.removed v (mem_sdiff.mpr ⟨hv,hvs⟩) hn
termination_by W.card
decreasing_by exact smaller



section ScanWork
variable {W A B Q : Finset V} {D : Finset E} {fam ls rs : Finset (Finset V)}

/-- The scan visits each retained merger-tree node exactly once. Set
operations at a node are charged as primitive operations. -/
structure ScanWork (p : HistoryData g Q W D fam) (R : Finset V) where
  out : ScanOutput g fam W R D
  steps : ℕ
  exactCount : steps = (historySets p).length

@[expose] def attachOut {DA DB : Finset E} {x y : V}
    (l : ScanOutput g ls A (insert x R) DA) (r : ScanOutput g rs B R DB)
    (sl : ∀ S ∈ ls, S ⊆ A) (sr : ∀ S ∈ rs, S ⊆ B)
    (d : Disjoint A B) (e : E) (hx : x ∈ A) (hy : y ∈ B)
    (he : (g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y))
    (ha : Disjoint A R) : ScanOutput g (insert (A ∪ B) (ls ∪ rs)) (A ∪ B) R (insert e (DA ∪ DB)) :=
  ⟨insert e (l.edges ∪ r.edges),
    fun f => if f = e then x else if f ∈ l.edges then l.head f else r.head f,
    insert_subset_insert _ (union_subset_union l.sub r.sub),
    computed_attach l.result r.result d ha sl sr e hx hy he⟩

def scanCounted {W : Finset V} {D : Finset E} {fam : Finset (Finset V)} (p : HistoryData g Q W D fam) (R : Finset V)
    (hQ : Q ⊆ R) (hit : ¬ Disjoint W R) : ScanWork p R :=
  match p with
  | .start W h => by
    have hr : W ⊆ R := by
      rcases h with h|h
      · exact Subset.trans h hQ
      · obtain ⟨x,hx,hxr⟩ := not_disjoint_iff.mp hit
        intro y hy
        rw [card_le_one.mp h y hy x hx]
        exact hxr
    refine ⟨⟨∅, g.a, Subset.refl _,⟨⟨by simp,?_⟩,⟨by simp,?_,?_⟩⟩⟩,1,rfl⟩
    · exact fun _ dx _ hv hx => False.elim (disjoint_left.mp dx hx (hr hv))
    · intro S hs e f he; simp [Enters] at he
    · intro S hs e he; simp [Enters] at he
  | @HistoryData.merge _ _ _ _ _ _ A B DA DB ls rs p q d e cross => by
    let x := if g.a e ∈ A then g.a e else g.b e
    let y := if g.a e ∈ A then g.b e else g.a e
    have hxy : x ∈ A ∧ y ∈ B ∧
        ((g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y)) := by
      by_cases h : g.a e ∈ A
      · rcases cross with ⟨ha,hb⟩|⟨hb,ha⟩
        · simp [x,y,h,hb]
        · exact (disjoint_left.mp d h ha).elim
      · rcases cross with ⟨ha,hb⟩|⟨hb,ha⟩
        · exact (h ha).elim
        · simp [x,y,h,hb,ha]
    if ha : Disjoint A R then
      have hb : ¬ Disjoint B R := fun h => hit (disjoint_union_left.mpr ⟨ha,h⟩)
      let l := scanCounted p (insert x R) (Subset.trans hQ (subset_insert _ _))
        (fun hh => disjoint_left.mp hh hxy.1 (mem_insert_self _ _))
      let r := scanCounted q R hQ hb
      exact ⟨attachOut l.out r.out p.history.sub q.history.sub d e hxy.1 hxy.2.1 hxy.2.2 ha,
        l.steps+r.steps+1,by rw [l.exactCount,r.exactCount]; simp [historySets,Nat.add_assoc]⟩
    else if hb : Disjoint B R then
      let r := scanCounted q (insert y R) (Subset.trans hQ (subset_insert _ _))
        (fun hh => disjoint_left.mp hh hxy.2.1 (mem_insert_self _ _))
      let l := scanCounted p R hQ ha
      let out : ScanOutput g (insert (A ∪ B) (ls ∪ rs)) (A ∪ B) R (insert e (DA ∪ DB)) := by
        rw [union_comm A B, union_comm ls rs, union_comm DA DB]
        exact attachOut r.out l.out q.history.sub p.history.sub d.symm e hxy.2.1 hxy.1
          (hxy.2.2.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)) hb
      exact ⟨out,l.steps+r.steps+1,by rw [l.exactCount,r.exactCount]; simp [historySets,Nat.add_assoc]⟩
    else
      let l := scanCounted p R hQ ha
      let r := scanCounted q R hQ hb
      have h := computed_pair l.out.result r.out.result d (Subset.refl _) (Subset.refl _)
        p.history.sub q.history.sub
      exact ⟨⟨l.out.edges ∪ r.out.edges, fun f => if f ∈ l.out.edges then l.out.head f else r.out.head f,
        Subset.trans (union_subset_union l.out.sub r.out.sub) (subset_insert _ _),
        ⟨h.rooted,h.guard.addTop h.rooted.supp⟩⟩,l.steps+r.steps+1,
        by rw [l.exactCount,r.exactCount]; simp [historySets,Nat.add_assoc]⟩

variable [Fintype V]

theorem scanCounted_bound (p : HistoryData g Q W D fam) (R : Finset V) (hq : Q ⊆ R) (hit : ¬ Disjoint W R) :
    (scanCounted p R hq hit).steps ≤ 2*Fintype.card V := by
  obtain ⟨v,hv,_⟩ := not_disjoint_iff.mp hit
  have h := historyNodes_bound p ⟨v,hv⟩
  have hs : W.card ≤ Fintype.card V := card_le_univ _
  rw [(scanCounted p R hq hit).exactCount]
  omega

end ScanWork
end PCTSP.ExecutableGrowthV8.Counted
