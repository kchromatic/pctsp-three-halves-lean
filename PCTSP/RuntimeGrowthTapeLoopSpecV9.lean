module

public import PCTSP.RuntimeGrowthTapePrefixV9
public import PCTSP.RuntimeGrowthTapeShapeV9
public import PCTSP.RuntimeGrowthTapeTransitionV9
public import PCTSP.RuntimeGrowthTapePrefixInitV9

@[expose] public section

namespace PCTSP.RuntimeGrowthTape
open Finset Growth WTAP.Frontier.Flow PCTSP.RuntimeGraphOps
open RuntimeScan (TypedMerge MergeHistory packMerge)
open Growth.Next (select sparseTable sparse_current Trigger Binding Tight)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)
local notation "inp" => packInput v e g Q flag c β

variable (p : Prefix g Q flag c β)

theorem step_selected (a : E ⊕ V) (t : ℚ)
    (pick : (select c β (sparseTable (rate v p.u.run)) (edgeOrder e) (vertexOrder v)).1 = some (a,t)) :
    step (inp,p.encode v e false) =
      perform (packCurrent v e p.u.run p.rs (p.ls.map (packMerge v e)) false) (rowTag v e a,t) := by
  have h := select_pack v e p.u.run p.rs (p.ls.map (packMerge v e)) false p.fam p.nodup
  rw [pick] at h
  change step (packCurrent v e p.u.run p.rs (p.ls.map (packMerge v e)) false) = _
  unfold step
  change (match choose (candidates (packCurrent v e p.u.run p.rs (p.ls.map (packMerge v e)) false)) with
    | none => _
    | some a => _) = _
  rw [h]
  rfl

theorem remaining_sub (t : ℚ) (ht : 0 ≤ t)
    (b : ∀ a, p.u.run.p.spent a + t*(rate v p.u.run).q.spent a ≤ β a)
    (l : ∀ a, p.u.run.p.load g a + t*(rate v p.u.run).q.load g a ≤ c a) :
    (p.u.advance (rate v p.u.run) t ht b l).run.remaining ⊆ p.u.run.remaining := by
  intro w hw
  have hl : (p.u.run.p.add (rate v p.u.run).q t ht).spent w < β w := (mem_filter.mp hw).2
  rw [Profile.spent_add] at hl
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg ht ((rate v p.u.run).q.spent_nonneg w))) hl⟩

theorem step_vertex (a : V) (t : ℚ)
    (pick : (select c β (sparseTable (rate v p.u.run)) (edgeOrder e) (vertexOrder v)).1 = some (.inr a,t)) :
    ∃ q : Prefix g Q flag c β, q.u.run.potential < p.u.run.potential ∧
      guardedStep inp (p.encode v e false) = q.encode v e false := by
  have cert := (sparse_current (rate v p.u.run)).least (edgeOrder_complete e) (vertexOrder_complete v) pick
  have hbind : 0 < t ∧ Binding (rate v p.u.run) t (.inr a) := by
    rcases cert.1 with h|h
    · obtain ⟨_,j,h,_⟩ := h
      cases h
    · exact h
  let z := p.u.advance (rate v p.u.run) t hbind.1.le cert.2.1.1 cert.2.1.2
  have sub := remaining_sub v p t hbind.1.le cert.2.1.1 cert.2.1.2
  have hv := hbind.2.1
  have hb := hbind.2.2
  have hold : a ∈ p.u.run.remaining := mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (p.u.run.budget a)
    (fun hs => hv.ne' (sum_eq_zero fun C _ => (rate v p.u.run).save a hs C))⟩
  have hnew : a ∉ z.run.remaining := by
    intro hx
    have hh : (p.u.run.p.add (rate v p.u.run).q t hbind.1.le).spent a < β a := (mem_filter.mp hx).2
    rw [Profile.spent_add,hb] at hh
    exact lt_irrefl _ hh
  have dec : z.run.potential < p.u.run.potential :=
    Nat.add_lt_add_left (card_lt_card ⟨sub,fun hn => hnew (hn hold)⟩) p.u.run.f.P.card
  let q : Prefix g Q flag c β := ⟨z,p.i+1,.advance p.trail dec (rate v p.u.run) t hbind.1.le rfl
    (.inl ⟨a,hv,hb⟩),p.rs,p.fam,p.nodup,p.ls,p.history,by have := p.log_count; omega,p.log_edges⟩
  refine ⟨q,dec,q.guard v e false _ ?_⟩
  rw [step_selected v e p (.inr a) t pick]
  exact perform_vertex_pack v e p.u.run p.rs (p.ls.map (packMerge v e)) p.fam p.nodup a t
    hbind.1.le cert.2.1.1 cert.2.1.2

theorem step_edge (j : E) (t : ℚ)
    (pick : (select c β (sparseTable (rate v p.u.run)) (edgeOrder e) (vertexOrder v)).1 = some (.inl j,t)) :
    ∃ q : Prefix g Q flag c β, q.u.run.potential < p.u.run.potential ∧
      guardedStep inp (p.encode v e false) = q.encode v e false := by
  have cert := (sparse_current (rate v p.u.run)).least (edgeOrder_complete e) (vertexOrder_complete v) pick
  have tr : (t = 0 ∧ Tight p.u.run j) ∨ (0 < t ∧ Binding (rate v p.u.run) t (.inl j)) := by
    rcases cert.1 with h|h
    · obtain ⟨hz,a,ha,hh⟩ := h
      cases ha
      exact .inl ⟨hz,hh⟩
    · exact .inr h
  have ht : 0 ≤ t := tr.elim (fun h => h.1.symm ▸ le_rfl) (fun h => h.1.le)
  let a := p.u.advance (rate v p.u.run) t ht cert.2.1.1 cert.2.1.2
  have hc : ∃ C ∈ a.run.f.P, j ∈ g.cut C := tr.elim (fun h => h.2.1)
    (fun h => (rate v p.u.run).cross h.2.1)
  have he : c j = a.run.p.load g j := by
    change c j = (p.u.run.p.add (rate v p.u.run).q t ht).load g j
    rw [Profile.load_add]
    rcases tr with ⟨hz,htight⟩ | ⟨_,hbind⟩
    · simpa only [hz,zero_mul,add_zero] using htight.2
    · exact hbind.2.symm
  let z := (a.merge hc he).val
  have sub := remaining_sub v p t ht cert.2.1.1 cert.2.1.2
  have dec : z.run.potential < p.u.run.potential :=
    (a.merge hc he).property.1.trans_le (Nat.add_le_add_left (card_le_card sub) p.u.run.f.P.card)
  have prof := (a.merge hc he).property.2
  have trail : Trail (p.i+1) z.run := by
    rcases tr with ⟨hz,htight⟩ | ⟨_,hbind⟩
    · refine .merge p.trail dec ?_ ⟨j,htight⟩
      rw [prof]
      change p.u.run.p.add (rate v p.u.run).q t ht = p.u.run.p
      cases h : p.u.run.p
      simp [Profile.add,hz]
    · exact .advance p.trail dec (rate v p.u.run) t ht prof (.inr ⟨j,hbind⟩)
  let A := p.u.forest.owner (g.a j)
  let B := p.u.forest.owner (g.b j)
  have fam : z.run.f.fam = insert (A ∪ B) p.u.run.f.fam := merge_fam a j hc he
  have part : z.run.f.P = insert (A ∪ B) ((p.u.run.f.P.erase A).erase B) := merge_P a j hc he
  have fresh : A ∪ B ∉ p.u.run.f.fam := merge_fresh a j hc
  have nd : (p.rs ++ [A ∪ B]).Nodup := by
    rw [List.nodup_append]
    refine ⟨p.nodup,by simp,?_⟩
    intro C hC C' hC' heq
    have hh : C' = A ∪ B := by simpa using hC'
    subst C'
    subst C
    exact fresh (p.fam ▸ List.mem_toFinset.mpr hC)
  have rfam : (p.rs ++ [A ∪ B]).toFinset = z.run.f.fam := by
    rw [List.toFinset_append,p.fam,fam]
    simp [union_singleton]
  have history : MergeHistory g Q (p.ls ++ [((A,B),j)]) z.run.f := by
    have hm := merge_owner_mem a j
    exact .snoc p.history A B j hm.1 hm.2 (merge_distinct a j hc)
      (p.u.forest.owner_in _) (p.u.forest.owner_in _) part fam (merge_D a j hc he).symm.subset
  let q : Prefix g Q flag c β := ⟨z,p.i+1,trail,p.rs ++ [A ∪ B],rfam,nd,p.ls ++ [((A,B),j)],
    history,by simp only [List.length_append,List.length_cons,List.length_nil]; have := p.log_count; omega,
    by simp only [List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,p.log_edges]
       rw [merge_D a j hc he]
       change p.u.run.f.D ∪ insert j ∅ = insert j p.u.run.f.D
       ext a
       simp⟩
  refine ⟨q,dec,q.guard v e false _ ?_⟩
  rw [step_selected v e p (.inl j) t pick]
  have h := perform_edge_pack v e p.u.run z.run p.rs (p.ls.map (packMerge v e)) p.fam p.nodup
    p.u.forest p.u.same j t ht cert.2.1.1 cert.2.1.2 part prof fresh
  rw [rowTag,h]
  simp [Prefix.encode,q,packMerge,A,B]

theorem step_none
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty) (base : Q.Nonempty)
    (pick : (select c β (sparseTable (rate v p.u.run)) (edgeOrder e) (vertexOrder v)).1 = none) :
    ∃ f : Finished g Q flag c β, FinishedMatch p f ∧
      guardedStep inp (p.encode v e false) = p.encode v e true := by
  have stop := (sparse_current (rate v p.u.run)).stop (edgeOrder_complete e) (vertexOrder_complete v) pick
  let f := ExecutableGrowthV8.finishAt (rate v p.u.run) stop.2 conn base
  refine ⟨f.val,f.property,p.guard v e true _ ?_⟩
  have h := select_pack v e p.u.run p.rs (p.ls.map (packMerge v e)) false p.fam p.nodup
  rw [pick] at h
  change step (packCurrent v e p.u.run p.rs (p.ls.map (packMerge v e)) false) = _
  unfold step
  change (match choose (candidates (packCurrent v e p.u.run p.rs (p.ls.map (packMerge v e)) false)) with
    | none => _
    | some a => _) = _
  rw [h]
  rfl

theorem step_refine
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty) (base : Q.Nonempty) :
    (∃ f : Finished g Q flag c β, FinishedMatch p f ∧
      guardedStep inp (p.encode v e false) = p.encode v e true) ∨
    (∃ q : Prefix g Q flag c β, q.u.run.potential < p.u.run.potential ∧
      guardedStep inp (p.encode v e false) = q.encode v e false) := by
  cases h : (select c β (sparseTable (rate v p.u.run)) (edgeOrder e) (vertexOrder v)).1 with
  | none => exact .inl (step_none v e p conn base h)
  | some a =>
    rcases a with ⟨a,t⟩
    cases a with
    | inl a => exact .inr (step_edge v e p a t h)
    | inr a => exact .inr (step_vertex v e p a t h)

theorem stopped_iterate (k : ℕ) :
    (guardedStep inp)^[k] (p.encode v e true) = p.encode v e true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,p.stop_step v e]

/-- At every remaining fuel budget exceeding the decreasing potential,
the native loop reaches a valid completed typed run, whose exact
chronological merger history is retained on the tape. -/
theorem iterate_refine
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty) (base : Q.Nonempty)
    (k : ℕ) (hk : p.u.run.potential < k) :
    ∃ q : Prefix g Q flag c β, ∃ f : Finished g Q flag c β,
      FinishedMatch q f ∧ (guardedStep inp)^[k] (p.encode v e false) = q.encode v e true := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rcases step_refine v e p conn base with ⟨f,hf,hs⟩ | ⟨q,hq,hs⟩
    · exact ⟨p,f,hf,by rw [Function.iterate_succ_apply,hs,stopped_iterate v e p k]⟩
    · obtain ⟨z,f,hf,he⟩ := ih q (by omega)
      exact ⟨z,f,hf,by rw [Function.iterate_succ_apply,hs,he]⟩

/-- Complete raw growth refinement, including exact arithmetic size
guard, exhaustion, the potential's iteration bound, and merger history. -/
theorem full_refine
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty) (base : Q.Nonempty)
    (hc : ∀ a, 0 ≤ c a) (hb : ∀ a, 0 ≤ β a) :
    ∃ q : Prefix g Q flag c β, ∃ f : Finished g Q flag c β,
      FinishedMatch q f ∧ full inp = q.encode v e true := by
  let p := initialPrefix (v := v) g Q flag c β base hc hb
  have hp := p.u.run.count
  have hcard := (Fintype.card_congr v).trans (Fintype.card_fin N)
  rw [hcard] at hp
  have hi : p.u.run.potential < iterations inp := by
    change p.u.run.potential < 2*N+1
    omega
  obtain ⟨q,f,hf,hq⟩ := iterate_refine v e p conn base (iterations inp) hi
  refine ⟨q,f,hf,?_⟩
  unfold full
  rw [initialPrefix_encode (v := v) (e := e) g Q flag c β base hc hb]
  exact hq

#print axioms full_refine
end PCTSP.RuntimeGrowthTape
