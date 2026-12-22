module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeMixedInputV10

@[expose] public section

namespace PCTSP.RuntimeMixed
open Finset Model Turing.MultiTapeTM WTAP.Frontier.Flow
attribute [local instance] Edges.prodType Edges.sumType
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

section Labels
variable (k : ℕ) (p : Input) (h : InputValid p)
local notation "g" => RuntimeInputV9.typedGraph p.1 h.base
local notation "r" => RuntimeInputV9.typedRoot p.1 h.base
local notation "c" => RuntimeInputV9.typedCost p.1
local notation "π" => RuntimeInputV9.typedPrize p.1
local notation "a" => edgePrize p
local notation "gg" => RuntimeInputV9.typedGraph (split k p) (split_valid k p h)
local notation "rr" => RuntimeInputV9.typedRoot (split k p) (split_valid k p h)
local notation "cc" => RuntimeInputV9.typedCost (split k p)
local notation "pp" => RuntimeInputV9.typedPrize (split k p)

@[simp] theorem label_root : vLabel k p (.inl r) = rr := Fin.ext rfl

theorem label_ends (t : newE k p) :
    ((gg).a (eLabel k p t),(gg).b (eLabel k p t)) =
      (vLabel k p ((Edges.subdivide g k).a t),vLabel k p ((Edges.subdivide g k).b t)) := by
  obtain ⟨e,i⟩ := t
  have he := RuntimeInputV9.rawNet_typedEnds (split k p) (split_valid k p h) (eLabel k p (e,i))
  rw [RuntimeInputV9.rawNet_record] at he
  have he' : RuntimeInputV9.ends (split k p) (eLabel k p (e,i)).val = rawEdge k p (eLabel k p (e,i)).val := by
    change ((List.range (ne p*(k+1))).map (rawEdge k p)).getD _ _ = _
    rw [RuntimeInputV9.mapRange_eq_ofFn]
    have hb : (eLabel k p (e,i)).val < ne p*(k+1) := by simpa using (eLabel k p (e,i)).isLt
    rw [List.getD_eq_getElem _ _ (by simpa using hb),List.getElem_ofFn]
  rw [he',rawEdge_spec k p h] at he
  exact Prod.ext (Fin.ext (congrArg Prod.fst he).symm) (Fin.ext (congrArg Prod.snd he).symm)

@[simp] theorem label_a (t : newE k p) : (gg).a (eLabel k p t) = vLabel k p ((Edges.subdivide g k).a t) :=
  congrArg Prod.fst (label_ends k p h t)
@[simp] theorem label_b (t : newE k p) : (gg).b (eLabel k p t) = vLabel k p ((Edges.subdivide g k).b t) :=
  congrArg Prod.snd (label_ends k p h t)

theorem label_cost (t : newE k p) : cc (eLabel k p t) = Edges.splitCost k c t := by
  obtain ⟨e,i⟩ := t
  change ((List.range (ne p*(k+1))).map (rawCost k p)).getD _ _ = _
  rw [RuntimeInputV9.mapRange_eq_ofFn]
  have hb : (eLabel k p (e,i)).val < ne p*(k+1) := by simpa using (eLabel k p (e,i)).isLt
  rw [List.getD_eq_getElem _ _ (by simpa using hb),List.getElem_ofFn,eLabel_val]
  have hd : (e.val*(k+1)+i.val)/(k+1) = e.val := by
    rw [Nat.mul_comm e.val, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt i.isLt,zero_add]
  simp [rawCost,Edges.splitCost,hd,RuntimeInputV9.typedCost]

theorem label_prize (v : newV k p) : pp (vLabel k p v) = Edges.splitPenalty k a π v := by
  change ((List.range (nv p+ne p*k)).map (rawPrize k p)).getD _ _ = _
  rw [RuntimeInputV9.mapRange_eq_ofFn]
  have hb : (vLabel k p v).val < nv p+ne p*k := (vLabel k p v).isLt
  rw [List.getD_eq_getElem _ _ (by simpa using hb),List.getElem_ofFn]
  cases v with
  | inl v =>
    rw [vLabel_old k p]
    simp [rawPrize,Edges.splitPenalty,RuntimeInputV9.typedPrize,v.isLt]
  | inr t =>
    obtain ⟨e,i⟩ := t
    rw [vLabel_new]
    have hn : ¬ nv p + e.val*k+i.val < nv p := by omega
    have hs : nv p + e.val*k+i.val - nv p = e.val*k+i.val := by omega
    have hd : (e.val*k+i.val)/k = e.val := by
      rw [Nat.mul_comm e.val, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt i.isLt,zero_add]
    simp [rawPrize,Edges.splitPenalty,hn,hs,hd,edgePrize]

end Labels

section Transport
variable {A B D I : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq I]
  [Fintype A] [Fintype B] [Fintype D] [Fintype I]
  {G : Graph A B} {G' : Graph D I} (v : A ≃ D) (e : B ≃ I)
  (ha : ∀ x, G'.a (e x) = v (G.a x)) (hb : ∀ x, G'.b (e x) = v (G.b x))

include ha hb

theorem cut_map (S : Finset A) : (G.cut S).map e.toEmbedding = G'.cut (S.map v.toEmbedding) := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  simp [Graph.cut,ha,hb]

theorem mapped_cut_sum {R : Type} [AddCommMonoid R] (z : I → R) (S : Finset A) :
    ∑ i ∈ G'.cut (S.map v.toEmbedding), z i = ∑ j ∈ G.cut S, z (e j) := by
  rw [← cut_map v e ha hb,Finset.sum_map]
  rfl

theorem cut_map_symm (S : Finset D) : G'.cut S = (G.cut (S.map v.symm.toEmbedding)).map e.toEmbedding := by
  rw [cut_map v e ha hb]
  congr 1
  ext a
  simp

theorem feasible_transport {r : A} {x : B → ℚ} {y : A → ℚ} (f : Feasible G r x y) :
    Feasible G' (v r) (x ∘ e.symm) (y ∘ v.symm) := by
  refine ⟨fun i => f.hx _,fun a => f.hy0 _,fun a => f.hy1 _,by simpa using f.hyr,?_⟩
  intro S hs i hi
  have hr : r ∉ S.map v.symm.toEmbedding := by simpa using hs
  have hv : v.symm i ∈ S.map v.symm.toEmbedding := by simpa using hi
  have hn := f.hcut (S.map v.symm.toEmbedding) hr (v.symm i) hv
  unfold mass at hn ⊢
  rw [cut_map_symm v e ha hb,Finset.sum_map]
  simpa using hn

theorem tour_transport_back {r : A} {W : Finset D} {z : I → ℕ} (ht : Tour G' (v r) W z) :
    Tour G r (W.map v.symm.toEmbedding) (z ∘ e) := by
  refine ⟨by simpa using ht.root,?_,?_,?_⟩
  · intro j hj
    obtain ⟨h1,h2⟩ := ht.supp (e j) hj
    simpa [ha,hb] using And.intro h1 h2
  · intro S hs j hj hw
    simp only [Function.comp_apply]
    rw [← mapped_cut_sum v e ha hb z S]
    exact ht.conn _ (by simpa using hs) (v j) (by simpa using hj) (by simpa using hw)
  · intro S
    simp only [Function.comp_apply]
    rw [← mapped_cut_sum v e ha hb z S]
    exact ht.even _

theorem connected_transport (conn : Connected G) : Connected G' := by
  intro S hne hnu
  let S' := S.map v.symm.toEmbedding
  have hne' : S'.Nonempty := by simpa [S'] using hne
  have hnu' : S' ≠ univ := by
    intro hu
    apply hnu
    ext x
    have hx : v.symm x ∈ S' := by rw [hu]; simp
    simpa [S'] using hx
  rw [cut_map_symm v e ha hb]
  exact (conn S' hne' hnu').map

omit ha hb

theorem value_transport (c : B → ℚ) (π : A → ℚ) (cc : I → ℚ) (pp : D → ℚ)
    (hc : ∀ b, cc (e b) = c b) (hp : ∀ a, pp (v a) = π a) (W : Finset D) (z : I → ℕ) :
    value c π (W.map v.symm.toEmbedding) (z ∘ e) = value cc pp W z := by
  unfold value cost counts
  congr 1
  · apply Fintype.sum_equiv e
    intro b
    simp [hc]
  · apply Fintype.sum_equiv v
    intro a
    simp [hp]

theorem lp_transport (c : B → ℚ) (π : A → ℚ) (cc : I → ℚ) (pp : D → ℚ)
    (hc : ∀ b, cc (e b) = c b) (hp : ∀ a, pp (v a) = π a) (x : B → ℚ) (y : A → ℚ) :
    lp cc pp (y ∘ v.symm) (x ∘ e.symm) = lp c π y x := by
  symm
  unfold lp cost
  congr 1
  · apply Fintype.sum_equiv e
    intro b; simp [hc]
  · apply Fintype.sum_equiv v
    intro a; simp [hp]
end Transport

end PCTSP.RuntimeMixed
