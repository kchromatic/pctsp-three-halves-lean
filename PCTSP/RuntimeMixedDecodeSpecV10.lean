module

public import PCTSP.RuntimeMixedDecodeV10
public import PCTSP.RuntimeMixedLiftV10

@[expose] public section

namespace PCTSP.RuntimeMixed
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
attribute [local instance] Edges.prodType Edges.sumType
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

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
local notation "vl" => vLabel k p
local notation "el" => eLabel k p
local notation "N" => Fin (RuntimeInputV9.n (split k p))
local notation "M" => Fin (RuntimeInputV9.m (split k p))
local notation "vr" => Equiv.refl (V p)
local notation "er" => Equiv.refl (E p)
local notation "V'" => Equiv.refl N
local notation "E'" => Equiv.refl M

variable (W : Finset (Fin (RuntimeInputV9.n (split k p)))) (z : Fin (RuntimeInputV9.m (split k p)) → ℕ)
local notation "U" => W.map (vl).symm.toEmbedding
local notation "zz" => z ∘ el
local notation "P" => RuntimeEuler.packN E' z
local notation "A" => mask V' W

include z
theorem readCount_packed (e : E p) (i : ℕ) (hi : i ≤ k) :
    readCount k P e.val i = Edges.flatten zz e i := by
  let j : Fin (k+1) := ⟨i,by omega⟩
  unfold readCount Edges.flatten
  rw [dif_pos hi,← show (el (e,j)).val = e.val*(k+1)+i from eLabel_val k p e j]
  exact RuntimeEuler.packN_get E' z (el (e,j))

theorem minLinks_packed (j : E p → ℕ) (hj : Edges.LeastLinks zz j) (e : E p) :
    minLinks k P e.val k = Edges.through zz j e := by
  apply le_antisymm
  · rw [Edges.through, ← readCount_packed k p z e (j e) (hj e).1]
    exact minLinks_le k P e.val k (j e) (hj e).1
  · obtain ⟨i,hi,he⟩ := minLinks_attains k P e.val k
    rw [he,readCount_packed k p z e i hi]
    exact (hj e).2 i hi

omit z
include W
theorem visitedAny_packed (e : E p) : visitedAny k p A e.val = true ↔ (Edges.visited U e).card ≠ 0 := by
  unfold visitedAny
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,hi,hb⟩
    have hp : i < k := List.mem_range.mp hi
    rw [← show (vl (.inr (e,⟨i,hp⟩))).val = nv p+e.val*k+i from vLabel_new k p e ⟨i,hp⟩] at hb
    have hb' : (vl (.inr (e,⟨i,hp⟩))) ∈ W := by
      rwa [show (mask V' W).getD (vl (.inr (e,⟨i,hp⟩))).val false = decide ((vl (.inr (e,⟨i,hp⟩))) ∈ W) from
        mask_get V' W _,decide_eq_true_eq] at hb
    apply card_ne_zero.mpr
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr hp,hp,?_⟩⟩
    exact mem_map.mpr ⟨_,hb',Equiv.symm_apply_apply (vl) _⟩
  · intro hn
    obtain ⟨i,hi⟩ := card_ne_zero.mp hn
    obtain ⟨hm,hp,hvis⟩ := mem_filter.mp hi
    refine ⟨i,List.mem_range.mpr hp,?_⟩
    rw [← show (vl (.inr (e,⟨i,hp⟩))).val = nv p+e.val*k+i from vLabel_new k p e ⟨i,hp⟩]
    rw [show (mask V' W).getD (vl (.inr (e,⟨i,hp⟩))).val false = decide ((vl (.inr (e,⟨i,hp⟩))) ∈ W) from
        mask_get V' W _,decide_eq_true_eq]
    obtain ⟨u,hu,he⟩ := mem_map.mp hvis
    have he' : (vl) (Sum.inr (e,⟨i,hp⟩)) = u := by
      rw [← he]; exact Equiv.apply_symm_apply (vl) u
    simpa only [he'] using hu

include z
theorem decodeCounts_spec (j : E p → ℕ) (hj : Edges.LeastLinks zz j) :
    decodeCounts k (p,(A,P)) = RuntimeEuler.packN er (Edges.decode U zz j c a) := by
  unfold decodeCounts RuntimeEuler.packN
  rw [RuntimeInputV9.mapRange_eq_ofFn]
  congr 1
  funext e
  change newCount k (p,(A,P)) e.val = Edges.decode U zz j c a e
  unfold newCount Edges.decode Edges.turn
  rw [minLinks_packed k p z j hj e]
  simp only [visitedAny_packed k p W e]
  rfl

section Visit
omit W z
variable (p₀ : RuntimeInputV9.Input) (h₀ : RuntimeInputV9.Valid p₀)
local notation "V0" => Fin (RuntimeInputV9.n p₀)
local notation "E0" => Fin (RuntimeInputV9.m p₀)
local notation "v0" => Equiv.refl V0
local notation "e0" => Equiv.refl E0
local notation "r0" => RuntimeInputV9.typedRoot p₀ h₀

theorem route_visit_iff (route : ExecutableEulerV8.Route V0 E0) (root i : V0) :
    i ∈ ExecutableEulerV8.visits root route ↔ i = root ∨ ∃ t ∈ route, t.2 = i := by
  induction route generalizing root with
  | nil => simp [ExecutableEulerV8.visits]
  | cons ab route ih =>
    rcases ab with ⟨e,j⟩
    simp [ExecutableEulerV8.visits,ih]
    tauto

theorem visitMask_spec (route : ExecutableEulerV8.Route V0 E0) :
    visitMask p₀ (RuntimeEuler.packRoute v0 e0 route) = mask v0 (ExecutableEulerV8.visits r0 route) := by
  unfold visitMask mask
  rw [RuntimeInputV9.mapRange_eq_ofFn]
  congr 1
  funext i
  change (decide (i.val = (r0).val) || (RuntimeEuler.packRoute v0 e0 route).any (fun t => decide (t.2 = i.val))) = decide (i ∈ ExecutableEulerV8.visits r0 route)
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  rw [route_visit_iff p₀ route r0 i]
  constructor
  · rintro (he|⟨t,ht,he⟩)
    · exact Or.inl (Fin.ext he)
    · obtain ⟨ab,hab,rfl⟩ := List.mem_map.mp ht
      exact Or.inr ⟨ab,hab,Fin.ext (of_decide_eq_true he)⟩
  · rintro (he|⟨ab,hab,he⟩)
    · exact Or.inl (congrArg Fin.val he)
    · refine Or.inr ⟨((e0 ab.1).val,(v0 ab.2).val),List.mem_map.mpr ⟨ab,hab,rfl⟩,?_⟩
      exact decide_eq_true (congrArg Fin.val he)
end Visit
include W z

/-- The actual native decoder returns the walk realizing `Edges.decode`.
The visit mask is the exact visit set of the new route. -/
theorem decodeResult_spec (route : ExecutableEulerV8.Route N M)
    (hr : RuntimeStrictBudget.RouteOutput (split k p) (split_valid k p h)
      (true,(A,(P,RuntimeEuler.packRoute V' E' route))) W z route)
    (j : E p → ℕ) (hj : Edges.LeastLinks zz j) :
    ∃ (W₀ : Finset (V p)) (route₀ : ExecutableEulerV8.Route (V p) (E p)),
      Edges.originals U ⊆ W₀ ∧ Tour g r W₀ (Edges.decode U zz j c a) ∧
      RuntimeStrictBudget.RouteOutput p.1 h.base
        (decodeResult k p (true,(A,(P,RuntimeEuler.packRoute V' E' route)))) W₀ (Edges.decode U zz j c a) route₀ := by
  have ht := split_tour k p h ((hr.walk (split k p) (split_valid k p h)).tour)
  obtain ⟨W₀,hs,ht₀⟩ := Edges.decode_tour ht hj c a
  let w := Edges.decode U zz j c a
  have hc : decodeCounts k (p,(A,P)) = RuntimeEuler.packN er w := decodeCounts_spec k p W z j hj
  let route₀ := ExecutableEulerV8.decode g (RuntimeEuler.order er) r w
  have h₀ := ExecutableEulerV8.decode_spec ht₀ _ (RuntimeEuler.order_all er)
  rcases h₀ with ⟨hv,hcl,hcnt,hvis,_⟩
  have hf : (RuntimeEuler.packN er w).sum = ExecutableEulerV8.total w := by
    simp [RuntimeEuler.packN,ExecutableEulerV8.total,List.sum_ofFn]
  have he : decodeRoute p.1 (RuntimeEuler.packN er w) = RuntimeEuler.packRoute vr er route₀ := by
    unfold decodeRoute
    rw [RuntimePreprocess.rawNet_netPack p.1 h.base,hf]
    exact RuntimeEuler.decode_spec g vr er w r
  refine ⟨W₀,route₀,hs,ht₀,?_,hv,hcl,hvis,hcnt⟩
  unfold decodeResult
  dsimp only
  rw [hc,he,visitMask_spec p.1 h.base,hvis]

#print axioms decodeResult_spec
end PCTSP.RuntimeMixed
