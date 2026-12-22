module

public import PCTSP.RuntimeGrowthTapeRateSpecV9
public import PCTSP.ExecutableGrowthV8

@[expose] public section

namespace PCTSP.RuntimeGrowthTape
open Finset Growth WTAP.Frontier.Flow WTAP.Frontier.ParityCut PCTSP.RuntimeGraphOps
open ExecutableGrowthV8
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)

theorem advanceRow_pack (s : Run g Q flag c β) (rs : List (Finset V)) (hs : List Merge)
    (done : Bool) (C : Finset V) (d : Rates s)
    (qtime : d.q.elapsed C = if live (packRow v s C) then 1 else 0)
    (qgrow : d.q.grow C = if active (packCurrent v e s rs hs done) (packRow v s C) then 1 else 0)
    (qpay : ∀ a : V, d.q.pay C a = if payChoice (packCurrent v e s rs hs done) (packRow v s C) =
      some (v a).val then 1 else 0)
    (t : ℚ) (ht : 0 ≤ t) (b : ∀ a, s.p.spent a + t*d.q.spent a ≤ β a)
    (l : ∀ a, s.p.load g a + t*d.q.load g a ≤ c a) :
    advanceRow (packCurrent v e s rs hs done) t (packRow v s C) =
      packRow v (d.advance t ht b l) C := by
  unfold advanceRow
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change s.p.elapsed C + (if live (packRow v s C) then t else 0) = s.p.elapsed C + t*d.q.elapsed C
      rw [qtime]
      split <;> simp
    · apply Prod.ext
      · change s.p.grow C + (if active (packCurrent v e s rs hs done) (packRow v s C) then t else 0) =
            s.p.grow C + t*d.q.grow C
        rw [qgrow]
        split <;> simp
      · change (List.range N).map (fun i => (values v (s.p.pay C)).getD i 0 +
            (if payChoice (packCurrent v e s rs hs done) (packRow v s C) = some i then t else 0)) =
          values v (fun a => s.p.pay C a + t*d.q.pay C a)
        apply WTAP.Frontier.Codec.tabulate
        intro i
        obtain ⟨a,rfl⟩ := v.surjective i
        rw [values_get]
        simp only [values,Equiv.symm_apply_apply]
        rw [qpay]
        split <;> simp

theorem owner_pack (s : Run g Q flag c β) (rs : List (Finset V)) (hs : List Merge)
    (done : Bool) (hr : rs.toFinset = s.f.fam) (rf : RecordedForest g Q)
    (same : s.f = rf.f) (a : V) :
    owner (packCurrent v e s rs hs done) (v a).val = mask v (rf.owner a) := by
  unfold owner
  simp only [rows,packCurrent,packState,List.find?_map]
  let test (C : Finset V) : Bool := live (packRow v s C) && (region (packRow v s C)).getD (v a).val false
  change region (((rs.find? test).map (packRow v s)).getD (([],false),(0,(0,[])))) = _
  have hp : rf.owner a ∈ s.f.P := by rw [same]; exact rf.owner_mem a
  have hm : rf.owner a ∈ rs := by rw [← List.mem_toFinset,hr]; exact s.f.top hp
  have ht : test (rf.owner a) = true := by
    simp only [test,live,region,packRow,mask_get,hp,rf.owner_in,decide_true,Bool.and_true]
  cases h : rs.find? test with
  | none =>
    have hfalse := List.find?_eq_none.mp h _ hm
    simp [ht] at hfalse
  | some A =>
    have htrue := List.find?_some h
    have hgood : A ∈ s.f.P ∧ a ∈ A := by
      simpa only [test,live,region,packRow,mask_get,Bool.and_eq_true,decide_eq_true_eq] using htrue
    have he := s.f.unique A hgood.1 (rf.owner a) hp a hgood.2 (rf.owner_in a)
    simp [he,region,packRow]

theorem merger_pack (s : Run g Q flag c β) (rs : List (Finset V)) (hs : List Merge)
    (done : Bool) (hr : rs.toFinset = s.f.fam) (rf : RecordedForest g Q)
    (same : s.f = rf.f) (j : E) :
    merger (packCurrent v e s rs hs done) (e j).val =
      ((mask v (rf.owner (g.a j)),mask v (rf.owner (g.b j))),(e j).val) := by
  unfold merger
  have h : record (packCurrent v e s rs hs done).1.1.1.1 (e j).val =
      (((v (g.a j)).val,(v (g.b j)).val),0) := netPack_record g v e j
  rw [h]
  dsimp only
  rw [owner_pack v e s rs hs done hr rf same,owner_pack v e s rs hs done hr rf same]


theorem advanceRows_pack (s : Run g Q flag c β) (rs : List (Finset V)) (hs : List Merge)
    (done : Bool) (hr : rs.toFinset = s.f.fam) (hn : rs.Nodup)
    (t : ℚ) (ht : 0 ≤ t) (b : ∀ a, s.p.spent a + t*(rate v s).q.spent a ≤ β a)
    (l : ∀ a, s.p.load g a + t*(rate v s).q.load g a ≤ c a) :
    (rs.map (packRow v s)).map (advanceRow (packCurrent v e s rs hs done) t) =
      rs.map (packRow v ((rate v s).advance t ht b l)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro C _
  exact advanceRow_pack v e s rs hs done C (rate v s) (live_pack v s C).symm
    (active_rate v e s rs hs done hr hn C).symm
    (fun a => (payChoice_rate v e s rs hs done hr hn C a).symm) t ht b l

/-- Close the two merging child rows; all old accounting coordinates
are preserved, including inactive regions. -/
theorem closeRow_pack (s s' : Run g Q flag c β) (A B C : Finset V)
    (hP : s'.f.P = insert (A ∪ B) ((s.f.P.erase A).erase B))
    (hprof : s'.p = s.p) (hC : C ≠ A ∪ B) :
    closeRow (mask v A) (mask v B) (packRow v s C) = packRow v s' C := by
  unfold closeRow
  simp only [region,live,packRow,hprof,hP]
  have ha : mask v C = mask v A ↔ C = A := (mask_inj v).eq_iff
  have hb : mask v C = mask v B ↔ C = B := (mask_inj v).eq_iff
  simp only [ha,hb,mem_insert,mem_erase,hC,false_or]
  by_cases h1 : C = A <;> by_cases h2 : C = B <;> by_cases h3 : C ∈ s.f.P <;> simp [h1,h2,h3]

theorem zeroRow_pack (s s' : Run g Q flag c β) (C : Finset V)
    (hC : C ∉ s.f.fam) (hC' : C ∈ s'.f.P) (hprof : s'.p = s.p) :
    zeroRow (packInput v e g Q flag c β) (mask v C) = packRow v s' C := by
  have ht := s.support C hC
  have hg := s.p.no_time C ht
  have hp := s.p.no_pay C hg
  simp [zeroRow,packInput,n,packRow,hC',hprof,ht,hg,hp,values,RuntimeActiveData.costList,List.ofFn_const]

theorem mergeRows_pack (s s' : Run g Q flag c β) (rs : List (Finset V)) (A B : Finset V)
    (hP : s'.f.P = insert (A ∪ B) ((s.f.P.erase A).erase B))
    (hprof : s'.p = s.p) (hnew : A ∪ B ∉ s.f.fam) (hr : rs.toFinset = s.f.fam)
    (j : E) :
    mergeRows (packInput v e g Q flag c β) (rs.map (packRow v s))
      ((mask v A,mask v B),(e j).val) =
        (rs ++ [A ∪ B]).map (packRow v s') := by
  simp only [mergeRows,List.map_append,List.map_cons,List.map_nil,List.map_map,maskOr_mask]
  congr 1
  · apply List.map_congr_left
    intro C hC
    apply closeRow_pack v s s' A B C hP hprof
    intro he
    subst C
    exact hnew (hr ▸ List.mem_toFinset.mpr hC)
  · congr 1
    exact zeroRow_pack v e s s' (A ∪ B) hnew (hP ▸ mem_insert_self _ _) hprof

#print axioms advanceRows_pack
#print axioms mergeRows_pack

theorem perform_vertex_pack (s : Run g Q flag c β) (rs : List (Finset V)) (hs : List Merge)
    (hr : rs.toFinset = s.f.fam) (hn : rs.Nodup) (a : V)
    (t : ℚ) (ht : 0 ≤ t) (b : ∀ a, s.p.spent a + t*(rate v s).q.spent a ≤ β a)
    (l : ∀ a, s.p.load g a + t*(rate v s).q.load g a ≤ c a) :
    perform (packCurrent v e s rs hs false) ((false,(v a).val),t) =
      packState v ((rate v s).advance t ht b l) rs hs false := by
  unfold perform
  simp only [Bool.false_eq_true,ite_false]
  change (((rs.map (packRow v s)).map (advanceRow (packCurrent v e s rs hs false) t),hs),false) = _
  rw [advanceRows_pack v e s rs hs false hr hn t ht b l]
  rfl

/-- The arithmetic update commutes with the discrete merge. On the right
the final typed state can be a zero-time merge or a positive-time merge;
only its exact profile and partition are needed. -/
theorem perform_edge_pack (s s' : Run g Q flag c β) (rs : List (Finset V)) (hs : List Merge)
    (hr : rs.toFinset = s.f.fam) (hn : rs.Nodup) (rf : RecordedForest g Q)
    (same : s.f = rf.f) (j : E)
    (t : ℚ) (ht : 0 ≤ t) (b : ∀ a, s.p.spent a + t*(rate v s).q.spent a ≤ β a)
    (l : ∀ a, s.p.load g a + t*(rate v s).q.load g a ≤ c a)
    (hP : s'.f.P = insert (rf.owner (g.a j) ∪ rf.owner (g.b j))
      ((s.f.P.erase (rf.owner (g.a j))).erase (rf.owner (g.b j))))
    (hprof : s'.p = (((rate v s).advance t ht b l).p))
    (hnew : rf.owner (g.a j) ∪ rf.owner (g.b j) ∉ s.f.fam) :
    perform (packCurrent v e s rs hs false) ((true,(e j).val),t) =
      packState v s' (rs ++ [rf.owner (g.a j) ∪ rf.owner (g.b j)])
        (hs ++ [((mask v (rf.owner (g.a j)),mask v (rf.owner (g.b j))),(e j).val)]) false := by
  have he := merger_pack v e s rs hs false hr rf same j
  have ha := advanceRows_pack v e s rs hs false hr hn t ht b l
  have hm := mergeRows_pack v e ((rate v s).advance t ht b l) s' rs
    (rf.owner (g.a j)) (rf.owner (g.b j)) hP hprof hnew hr j
  unfold perform
  simp only [ite_true]
  rw [he]
  change ((mergeRows (packInput v e g Q flag c β)
    ((rs.map (packRow v s)).map (advanceRow (packCurrent v e s rs hs false) t)) _,
    hs ++ [_]),false) = _
  rw [ha,hm]
  rfl

#print axioms perform_edge_pack
end PCTSP.RuntimeGrowthTape
