module

public import PCTSP.RuntimeGrowthTapeRateSpecV9
public import PCTSP.RuntimeGrowthSelectionV9

@[expose] public section

namespace PCTSP.RuntimeGrowthTape
open Finset Growth WTAP.Frontier.Flow PCTSP.RuntimeGraphOps
open ExecutableGrowthV8
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)
variable (s : Run g Q flag c β) (rs : List (Finset V)) (hs : List Merge) (done : Bool)
variable (hr : rs.toFinset = s.f.fam) (hn : rs.Nodup)

include hr hn in
theorem payRate_pack (a : V) :
    payRate (packCurrent v e s rs hs done) (v a).val = (rate v s).q.spent a := by
  unfold payRate
  change ((rs.map (packRow v s)).map (fun r => if payChoice (packCurrent v e s rs hs done) r =
      some (v a).val then (1:ℚ) else 0)).sum = _
  rw [List.map_map]
  rw [← List.sum_toFinset _ hn,hr]
  trans ∑ C ∈ s.f.fam, (rate v s).q.pay C a
  · exact sum_congr rfl fun C _ => payChoice_rate v e s rs hs done hr hn C a
  unfold Profile.spent
  refine sum_subset (subset_univ _) ?_
  intro C _ hc
  exact (rate v s).q.no_pay C ((rate v s).q.no_time C ((rate v s).support C
    (fun h => hc (s.f.top h)))) a

include hr hn in
theorem edgeRate_pack (a : E) :
    edgeRate (packCurrent v e s rs hs done) (e a).val = (rate v s).q.load g a := by
  unfold edgeRate
  change ((rs.map (packRow v s)).map (fun r => if active (packCurrent v e s rs hs done) r &&
      cross (packInput v e g Q flag c β) (region r) (e a).val then (1:ℚ) else 0)).sum = _
  rw [List.map_map]
  have h (C : Finset V) :
      (if active (packCurrent v e s rs hs done) (packRow v s C) &&
        cross (packInput v e g Q flag c β) (region (packRow v s C)) (e a).val then (1:ℚ) else 0) =
      if a ∈ g.cut C then (rate v s).q.grow C else 0 := by
    change (if active (packCurrent v e s rs hs done) (packRow v s C) &&
        cross (packInput v e g Q flag c β) (mask v C) (e a).val then (1:ℚ) else 0) = _
    rw [cross_pack]
    by_cases hc : a ∈ g.cut C
    · simpa only [hc,decide_true,Bool.and_true,ite_true] using
        active_rate v e s rs hs done hr hn C
    · simp [hc]
  rw [← List.sum_toFinset _ hn,hr]
  trans ∑ C ∈ s.f.fam, if a ∈ g.cut C then (rate v s).q.grow C else 0
  · exact sum_congr rfl fun C _ => h C
  unfold Profile.load
  refine sum_subset (subset_univ _) ?_
  intro C _ hc
  simp [(rate v s).q.no_time C ((rate v s).support C (fun h => hc (s.f.top h)))]

include hr hn in
theorem edgeCandidate_pack (a : E) :
    edgeCandidate (packCurrent v e s rs hs done) (e a).val =
      ((Growth.Next.candidate c β (Growth.Next.sparseTable (rate v s)) (.inl a)).toList.map
        (fun t => ((true,(e a).val),t))) := by
  have cur := Growth.Next.sparse_current (rate v s)
  unfold edgeCandidate
  simp only [Growth.Next.candidate]
  change (if separated (packCurrent v e s rs hs done) (e a).val &&
      decide (load (packCurrent v e s rs hs done) (e a).val = (values e c).getD (e a).val 0)
     then [((true,(e a).val),0)] else if 0 < edgeRate (packCurrent v e s rs hs done) (e a).val then
       [((true,(e a).val),((values e c).getD (e a).val 0 - load (packCurrent v e s rs hs done) (e a).val) / edgeRate (packCurrent v e s rs hs done) (e a).val)] else []) = _
  rw [separated_pack v e s rs hs done hr,load_pack v e s rs hs done hr hn,edgeRate_pack v e s rs hs done hr hn,
    values_get,cur.load,cur.edge]
  have he : (Growth.Next.sparseTable (rate v s)).separated a =
      decide (∃ C ∈ s.f.P, a ∈ g.cut C) := by
    exact Bool.eq_iff_iff.mpr (by rw [cur.sep]; simp)
  rw [he]
  by_cases h : ∃ C ∈ s.f.P, a ∈ g.cut C <;> by_cases k : s.p.load g a = c a <;>
    by_cases l : 0 < (rate v s).q.load g a <;> simp [h,k,l]

include hr hn in
theorem vertexCandidate_pack (a : V) :
    vertexCandidate (packCurrent v e s rs hs done) (v a).val =
      ((Growth.Next.candidate c β (Growth.Next.sparseTable (rate v s)) (.inr a)).toList.map
        (fun t => ((false,(v a).val),t))) := by
  have cur := Growth.Next.sparse_current (rate v s)
  unfold vertexCandidate
  simp only [Growth.Next.candidate]
  change (if 0 < payRate (packCurrent v e s rs hs done) (v a).val then
      [((false,(v a).val),((values v β).getD (v a).val 0 - spent (packCurrent v e s rs hs done) (v a).val) /
      payRate (packCurrent v e s rs hs done) (v a).val)] else []) = _
  rw [payRate_pack v e s rs hs done hr hn,spent_pack v e s rs hs done hr hn,values_get,cur.spent,cur.pay]
  split <;> simp_all


/-- Dropping absent candidates and encoding the remaining rows preserves the
exact left-biased scan. -/
theorem scan_present {A : Type} (f : A → Option ℚ) (tag : A → Bool × ℕ) (xs : List A) :
    (Growth.Next.scan (fun a : Event => some a.2) (xs.flatMap fun a =>
      (f a).toList.map (fun t => (tag a,t)))).1 =
    ((Growth.Next.scan f xs).1).map (fun p => ((tag p.1,p.2),p.2)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : f a with
    | none => simpa [Growth.Next.scan,h] using ih
    | some t =>
      simp only [List.flatMap_cons,h,Option.toList_some,List.map_cons,List.map_nil,List.singleton_append,
        Growth.Next.scan,ih]
      cases hz : (Growth.Next.scan f xs).1 with
      | none => rfl
      | some b =>
        simp only [Option.map_some]
        split <;> rfl

def edgeOrder := (List.finRange M).map e.symm
theorem edgeOrder_complete (a : E) : a ∈ edgeOrder e :=
  List.mem_map.mpr ⟨e a,List.mem_finRange _,e.symm_apply_apply _⟩

def rowTag : E ⊕ V → Bool × ℕ
  | .inl a => (true,(e a).val)
  | .inr a => (false,(v a).val)

include hr hn in
theorem candidates_pack :
    candidates (packCurrent v e s rs hs done) =
      (Growth.Next.order (edgeOrder e) (vertexOrder v)).flatMap (fun a =>
        (Growth.Next.candidate c β (Growth.Next.sparseTable (rate v s)) a).toList.map
          (fun t => (rowTag v e a,t))) := by
  unfold candidates Growth.Next.order edgeOrder vertexOrder
  have hm : m (packCurrent v e s rs hs done).1 = M := by simp [m,packCurrent,packInput]
  have hv : n (packCurrent v e s rs hs done).1 = N := rfl
  rw [hm,hv]
  have rm : List.range M = (List.finRange M).map (fun i => i.val) := by simp
  have rn : List.range N = (List.finRange N).map (fun i => i.val) := by simp
  rw [rm,rn,List.flatMap_append]
  congr 1
  · simp only [List.flatMap_map]
    congr 1
    funext a
    obtain ⟨b,rfl⟩ := e.surjective a
    simpa only [Function.comp_apply,rowTag,e.symm_apply_apply] using
      edgeCandidate_pack v e s rs hs done hr hn b
  · simp only [List.flatMap_map]
    congr 1
    funext a
    obtain ⟨b,rfl⟩ := v.surjective a
    simpa only [Function.comp_apply,rowTag,v.symm_apply_apply] using
      vertexCandidate_pack v e s rs hs done hr hn b

include hr hn in
theorem select_pack :
    choose (candidates (packCurrent v e s rs hs done)) =
      ((Growth.Next.select c β (Growth.Next.sparseTable (rate v s)) (edgeOrder e) (vertexOrder v)).1).map
        (fun p => (rowTag v e p.1,p.2)) := by
  rw [candidates_pack v e s rs hs done hr hn,choose_eq_scan,scan_present]
  unfold Growth.Next.select
  rw [Option.map_map]
  rfl

end PCTSP.RuntimeGrowthTape
