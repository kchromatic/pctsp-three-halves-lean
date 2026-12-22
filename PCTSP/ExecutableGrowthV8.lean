module

public import PCTSP.SparseGrowthV6
public import PCTSP.ExecutableSupplementV7

@[expose] public section

/-! Executable ordered growth with retained merger histories, using the
existing growth accounting proof as an invariant. -/
namespace PCTSP.ExecutableGrowthV8
open Finset Growth Scan ExecutableSupplementV7
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}

/-- The owner map and merger histories are runtime data. -/
structure RecordedForest (g : Graph V E) (Q : Finset V) where
  f : Forest g Q
  owner : V → Finset V
  owner_mem : ∀ v, owner v ∈ f.P
  owner_in : ∀ v, v ∈ owner v
  data : ∀ A ∈ f.P, HistoryData g Q A (f.Dof A) (f.famOf A)

namespace RecordedForest
omit [Fintype E] in
def initial (g : Graph V E) (Q : Finset V) (hne : Q.Nonempty) :
    {a : RecordedForest g Q // a.f.D = ∅} := by
  let P := insert Q ((univ \ Q).image fun v => ({v} : Finset V))
  have mem (A) (h : A ∈ P) : A = Q ∨ ∃ v ∉ Q, A = ({v} : Finset V) := by
    rcases mem_insert.mp h with he|h
    · exact .inl he
    obtain ⟨v,hv,he⟩ := mem_image.mp h
    exact .inr ⟨v,(mem_sdiff.mp hv).2,he.symm⟩
  have hist : ∀ A ∈ P, History g Q A ∅ {A} := by
    intro A ha
    apply History.start
    rcases mem A ha with rfl|⟨v,_,rfl⟩
    · exact .inl (Subset.refl _)
    · simp
  have ne : ∀ A ∈ P, A.Nonempty := by
    intro A ha
    rcases mem A ha with h|⟨v,_,rfl⟩
    · exact h.symm ▸ hne
    · simp
  have cov (v : V) : ∃ A ∈ P, v ∈ A := by
    by_cases h : v ∈ Q
    · exact ⟨Q,mem_insert_self _ _,h⟩
    exact ⟨{v}, mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)),
      mem_singleton_self _⟩
  have uniq : ∀ A ∈ P, ∀ B ∈ P, ∀ v ∈ A, v ∈ B → A = B := by
    intro A ha B hb v hva hvb
    rcases mem A ha with rfl|⟨u,hu,rfl⟩ <;> rcases mem B hb with h|⟨w,hw,h⟩ <;>
      subst_vars <;> simp_all
  let f : Forest g Q := ⟨P, fun _ => ∅, fun A => {A},hist,ne,cov,uniq,
    ⟨Q,mem_insert_self _ _,Subset.refl _⟩⟩
  let owner := fun v => if v ∈ Q then Q else {v}
  have hom (v : V) : owner v ∈ f.P := by
    change owner v ∈ P
    by_cases h : v ∈ Q
    · simp [owner,h,P]
    · rw [show owner v = {v} from if_neg h]
      exact mem_insert_of_mem (mem_image_of_mem (fun v => ({v} : Finset V))
        (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  have hoc (v : V) : v ∈ owner v := by simp [owner]; split <;> simp_all
  let data : ∀ A ∈ f.P, HistoryData g Q A (f.Dof A) (f.famOf A) :=
    fun A h => HistoryData.start A (by
      rcases mem A h with rfl|⟨v,_,rfl⟩
      · exact .inl (Subset.refl _)
      · simp)
  exact ⟨⟨f,owner,hom,hoc,data⟩,by ext e; simp [Forest.D,f]⟩

variable (a : RecordedForest g Q)
omit [Fintype V] in
def merge {e : E} (cross : ∃ A ∈ a.f.P, e ∈ g.cut A) :
    {z : RecordedForest g Q // z.f.P.card < a.f.P.card ∧ a.f.fam ⊆ z.f.fam ∧ z.f.D ⊆ insert e a.f.D} := by
  let f := a.f
  let A := a.owner (g.a e)
  let B := a.owner (g.b e)
  have ha : A ∈ f.P := a.owner_mem _
  have hb : B ∈ f.P := a.owner_mem _
  have hu : g.a e ∈ A := a.owner_in _
  have hv : g.b e ∈ B := a.owner_in _
  have hn : A ≠ B := by
    intro hab
    have hvA : g.b e ∈ A := hab.symm ▸ hv
    obtain ⟨C,hc,he⟩ := cross
    rcases (mem_filter.mp he).2 with ⟨h,h'⟩|⟨h,h'⟩
    · exact h' ((f.unique A ha C hc _ hu h) ▸ hvA)
    · exact h' ((f.unique A ha C hc _ hvA h) ▸ hu)
  let U := A ∪ B
  let rest := (f.P.erase A).erase B
  let P := insert U rest
  let Dof := fun C => if C = U then insert e (f.Dof A ∪ f.Dof B) else f.Dof C
  let famOf := fun C => if C = U then insert U (f.famOf A ∪ f.famOf B) else f.famOf C
  have old {C} (h : C ∈ rest) : C ∈ f.P := (mem_erase.mp (mem_erase.mp h).2).2
  have apart {C} (h : C ∈ rest) : Disjoint C U :=
    disjoint_union_right.mpr ⟨f.disjoint (old h) ha (mem_erase.mp (mem_erase.mp h).2).1,
      f.disjoint (old h) hb (mem_erase.mp h).1⟩
  have hU : U ∉ rest := by
    intro h
    have hm : g.a e ∈ U := mem_union_left _ hu
    exact disjoint_left.mp (apart h) hm hm
  have hist : ∀ C ∈ P, History g Q C (Dof C) (famOf C) := by
    intro C hc
    rcases mem_insert.mp hc with rfl|h
    · simp only [Dof, famOf, if_true]
      exact History.merge (f.hist A ha) (f.hist B hb) (f.disjoint ha hb hn) e (.inl ⟨hu,hv⟩)
    · have hne : C ≠ U := fun h' => hU (h' ▸ h)
      simp only [Dof, famOf, if_neg hne]
      exact f.hist _ (old h)
  have ne : ∀ C ∈ P, C.Nonempty := by
    intro C hc
    rcases mem_insert.mp hc with rfl|h
    · exact ⟨g.a e,mem_union_left _ hu⟩
    exact f.nonempty _ (old h)
  have map (C) (h : C ∈ f.P) :
      ∃ S ∈ P, C ⊆ S ∧ f.famOf C ⊆ famOf S := by
    by_cases hca : C = A
    · subst C
      refine ⟨U, mem_insert_self _ _, subset_union_left, ?_⟩
      simp only [famOf, if_true]
      exact Subset.trans subset_union_left (subset_insert _ _)
    by_cases hcb : C = B
    · subst C
      refine ⟨U, mem_insert_self _ _, subset_union_right, ?_⟩
      simp only [famOf, if_true]
      exact Subset.trans subset_union_right (subset_insert _ _)
    have hrest := mem_erase.mpr ⟨hcb,mem_erase.mpr ⟨hca,h⟩⟩
    have hne : C ≠ U := fun h' => hU (h' ▸ hrest)
    exact ⟨C, mem_insert_of_mem hrest, Subset.refl _, by simp [famOf,hne]⟩
  have cov (v : V) : ∃ C ∈ P, v ∈ C := by
    obtain ⟨C,hc,h⟩ := f.cover v
    obtain ⟨S,hs,hsub,_⟩ := map _ hc
    exact ⟨S,hs,hsub h⟩
  have uniq : ∀ C ∈ P, ∀ S ∈ P, ∀ v ∈ C, v ∈ S → C = S := by
    intro C hc S hs v h1 h2
    rcases mem_insert.mp hc with rfl|h <;> rcases mem_insert.mp hs with rfl|k
    · rfl
    · exact (disjoint_left.mp (apart k) h2 h1).elim
    · exact (disjoint_left.mp (apart h) h1 h2).elim
    · exact f.unique C (old h) S (old k) _ h1 h2
  have base : ∃ S ∈ P, Q ⊆ S := by
    obtain ⟨C,hc,hq⟩ := f.base
    obtain ⟨S,hs,hsub,_⟩ := map _ hc
    exact ⟨S,hs,Subset.trans hq hsub⟩
  let z : Forest g Q := ⟨P,Dof,famOf,hist,ne,cov,uniq,base⟩
  let newOwner := fun v => if a.owner v = A ∨ a.owner v = B then U else a.owner v
  have newMem (v : V) : newOwner v ∈ z.P := by
    change newOwner v ∈ P
    unfold newOwner
    split
    · exact mem_insert_self _ _
    · rename_i h
      push_neg at h
      exact mem_insert_of_mem (mem_erase.mpr ⟨h.2,mem_erase.mpr ⟨h.1,a.owner_mem v⟩⟩)
  have newIn (v : V) : v ∈ newOwner v := by
    unfold newOwner
    split
    · rename_i h
      rcases h with h | h
      · exact mem_union_left _ (h ▸ a.owner_in v)
      · exact mem_union_right _ (h ▸ a.owner_in v)
    · exact a.owner_in v
  let data : ∀ C ∈ z.P, HistoryData g Q C (z.Dof C) (z.famOf C) := fun C hc => by
    if heq : C = U then
      subst C
      change HistoryData g Q U (Dof U) (famOf U)
      simp only [Dof,famOf,if_true]
      exact HistoryData.merge (a.data A ha) (a.data B hb) (f.disjoint ha hb hn) e (.inl ⟨hu,hv⟩)
    else
      have h := (mem_insert.mp hc).resolve_left heq
      change HistoryData g Q C (Dof C) (famOf C)
      simp only [Dof,famOf,if_neg heq]
      exact a.data C (old h)
  refine ⟨⟨z,newOwner,newMem,newIn,data⟩,?_,?_,?_⟩
  · change (insert U rest).card < f.P.card
    rw [card_insert_of_notMem hU]
    have h1 := card_erase_add_one ha
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hn.symm,hb⟩)
    unfold rest
    omega
  · intro X hX
    obtain ⟨Y,hy,hxy⟩ := mem_biUnion.mp hX
    obtain ⟨Z,hz,_,hyz⟩ := map _ hy
    exact mem_biUnion.mpr ⟨Z,hz,hyz hxy⟩
  · intro i hi
    change i ∈ P.biUnion Dof at hi
    obtain ⟨Y,hy,hiy⟩ := mem_biUnion.mp hi
    rcases mem_insert.mp hy with rfl|h
    · simp only [Dof, if_true, mem_insert, mem_union] at hiy
      exact mem_insert.mpr (hiy.imp_right (fun k => k.elim
        (fun k => mem_biUnion.mpr ⟨A,ha,k⟩) (fun k => mem_biUnion.mpr ⟨B,hb,k⟩)))
    · have hne : Y ≠ U := fun h' => hU (h' ▸ h)
      simp only [Dof, if_neg hne] at hiy
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨Y,old h,hiy⟩)


end RecordedForest

/-- Sparse deterministic payer choice; profile sums over all subsets occur
only in the correctness proof, not in the executable rate calculation. -/
def orderedRates (s : Run g Q flag c β) (order : List V) (complete : ∀ v, v ∈ order) :
    {d : Rates s // ∀ C v, d.q.pay C v = orderedPay s order C v} := by
  let sp (C : Finset V) := order.find? (fun v => decide (v ∈ C ∧ Next.sparseSpent s v < β v))
  have sp_eq (C : Finset V) : sp C = payer s order C := (Next.payer_from_sparse s order C).symm
  let debit (C : Finset V) := C ∈ s.f.P ∧ Disjoint C Q ∧ (sp C).isSome
  let act (C : Finset V) := debit C ∨ (C ∈ s.f.P ∧ ¬Disjoint C Q ∧ flag = true)
  let time (C : Finset V) : ℚ := if C ∈ s.f.P then 1 else 0
  let grow (C : Finset V) : ℚ := if act C then 1 else 0
  let pay (C : Finset V) (v : V) : ℚ :=
    if debit C then if sp C = some v then 1 else 0 else 0
  have found (C) (h : debit C) : ∃ v, sp C = some v := by
    have hs := h.2.2
    cases he : sp C with
    | none => simp [he] at hs
    | some w => exact ⟨w,rfl⟩
  have liveDebit (C) (hc : C ∈ s.f.P) (hd : Disjoint C Q) (v) (hv : v ∈ C)
      (hl : s.p.spent v < β v) : debit C := by
    refine ⟨hc,hd,?_⟩
    rw [sp_eq]
    cases he : payer s order C with
    | none =>
      have hn := List.find?_eq_none.mp he v (complete v)
      simp [eligible,hv,hl] at hn
    | some w => rfl
  have ha (C) (h : act C) : C ∈ s.f.P := h.elim And.left And.left
  have ht (v : V) : (∑ C : Finset V, if v ∈ C then time C else 0) = 1 := by
    obtain ⟨A,hA,hv⟩ := s.f.cover v
    rw [sum_eq_single A]
    · simp [hv,time,hA]
    · intro B _ hn
      by_cases hB : B ∈ s.f.P
      · have hb : v ∉ B := fun h => hn (s.f.unique _ hB _ hA v h hv)
        simp [hb]
      simp [time,hB]
    · simp
  have hshort (C) : grow C ≤ time C := by
    by_cases h : act C
    · simp [grow,h,time,ha C h]
    simp [grow,h,time]
    split <;> norm_num
  have hpaid (C) : (∑ v, pay C v) = if Disjoint C Q then grow C else 0 := by
    by_cases h : debit C
    · obtain ⟨v,hv⟩ := found C h
      simp [pay,h,h.2.1,grow,show act C from Or.inl h,hv,eq_comm]
    by_cases hd : Disjoint C Q
    · have hnot : ¬act C := fun a => a.elim h fun k => k.2.1 hd
      simp [pay,h,hd,grow,hnot]
    simp [pay,h,hd]
  have hpos (C v) : 0 ≤ pay C v := by
    unfold pay
    split_ifs <;> norm_num
  have hs (C v) (hp : pay C v ≠ 0) : v ∈ C ∧ s.p.spent v < β v := by
    by_cases h : debit C
    · have he : sp C = some v := by
        by_contra hn
        simp [pay,h,hn] at hp
      exact payer_eligible ((sp_eq C).symm.trans he)
    simp [pay,h] at hp
  have hin (hf : flag = false) (C) (h : ¬Disjoint C Q) : grow C = 0 := by
    have hn : ¬ act C := fun a =>
      a.elim (fun d => h d.2.1) fun k => Bool.false_ne_true (hf.symm.trans k.2.2)
    exact if_neg hn
  let q : Profile Q flag := ⟨time,grow,pay,fun u v => (ht u).trans (ht v).symm,
    fun C => by unfold grow; split <;> norm_num, hshort,hpaid,hpos,
    fun C v h => Classical.byContradiction fun hn => h (hs C v hn).1,hin⟩
  have active (C) (h : act C) : 0 < q.grow C := by simp [q,grow,h]
  have live (C) (hc : C ∈ s.f.P) (hd : Disjoint C Q) (v) (hv : v ∈ C)
      (hl : s.p.spent v < β v) : 0 < q.grow C :=
    active C (.inl (liveDebit C hc hd v hv hl))
  have bt (C) : q.elapsed C = 0 ∨ q.elapsed C = 1 := by
    change time C = 0 ∨ time C = 1
    unfold time
    split <;> simp
  have bg (C) : q.grow C = 0 ∨ q.grow C = 1 := by
    change grow C = 0 ∨ grow C = 1
    unfold grow
    split <;> simp
  have bp (C v) : q.pay C v = 0 ∨ q.pay C v = 1 := by
    change pay C v = 0 ∨ pay C v = 1
    unfold pay
    split_ifs <;> simp
  refine ⟨⟨q,bt,bg,bp,fun C hn => if_neg hn,fun hf C hc hd => active C (.inr ⟨hc,hd,hf⟩),
    live, ?_, ?_⟩,?_⟩
  · intro C h hd
    have hn : C ∈ s.f.P := by
      by_contra hn
      have hh : q.elapsed C = 0 := if_neg hn
      exact not_lt_of_ge (q.nonneg C) (h.trans_eq hh)
    refine s.exhaust hn fun v hv => (s.budget v).eq_or_lt.elim id fun hl => ?_
    have he : q.grow C = 1 := if_pos (show act C from .inl (liveDebit C hn hd v hv hl))
    have ht' : q.elapsed C = 1 := if_pos hn
    exact (h.ne (he.trans ht'.symm)).elim
  · intro v h S
    by_contra hn
    exact (hs S v hn).2.ne h

  · intro C v
    change pay C v = orderedPay s order C v
    by_cases h : debit C
    · simp [pay,h,orderedPay,h.1,h.2.1,sp_eq]
    by_cases hc : C ∈ s.f.P ∧ Disjoint C Q
    · have hp : payer s order C ≠ some v := fun hv => h (liveDebit C hc.1 hc.2 v (payer_eligible hv).1 (payer_eligible hv).2)
      simp [pay,h,orderedPay,hc,hp]
    · simp [pay,h,orderedPay,hc]


section Cache

/-- Materialize key/value rows once. The result is a lookup closure over
those rows, so subsequent events do not reevaluate prior rate choices. -/
def cache {A : Type} [DecidableEq A] (S : Finset A) (f : A → ℚ) : A → ℚ :=
  let rows := S.image (fun a => (a,f a))
  fun a => ∑ row ∈ rows, if row.1 = a then row.2 else 0

theorem cache_eq {A : Type} [DecidableEq A] (S : Finset A) (f : A → ℚ) (a : A) :
    cache S f a = if a ∈ S then f a else 0 := by
  unfold cache
  rw [sum_image]
  · simp
  · intro x hx y hy he
    exact congrArg Prod.fst he

/-- Cache the elapsed, active and payment columns on the actual growth
family only. All other coordinates vanish by the current invariant. -/
def snapshotProfile (s : Run g Q flag c β) : {p : Profile Q flag // p = s.p} := by
  let elapsed := cache s.f.fam s.p.elapsed
  let grow := cache s.f.fam s.p.grow
  let pc := cache (s.f.fam.product univ) (fun pair : Finset V × V => s.p.pay pair.1 pair.2)
  let pay := fun C v => pc (C,v)
  have he : elapsed = s.p.elapsed := by
    funext C
    rw [show elapsed C = _ from cache_eq _ _ _]
    split
    · rfl
    · rename_i h; exact (s.support C h).symm
  have hg : grow = s.p.grow := by
    funext C
    rw [show grow C = _ from cache_eq _ _ _]
    split
    · rfl
    · rename_i h; exact (s.p.no_time C (s.support C h)).symm
  have hp : pay = s.p.pay := by
    funext C v
    simp only [pay,pc,cache_eq,mem_product,mem_univ,and_true]
    split
    · rfl
    · rename_i h; exact (s.p.no_pay C (s.p.no_time C (s.support C (by simpa using h))) v).symm
  let out : Profile Q flag := ⟨elapsed,grow,pay,by rw [he]; exact s.p.equal,
    by rw [hg]; exact s.p.nonneg, by rw [he,hg]; exact s.p.short,
    by rw [hp,hg]; exact s.p.paid,by rw [hp]; exact s.p.positive,
    by rw [hp]; exact s.p.outside,by rw [hg]; exact s.p.inactive⟩
  refine ⟨out,?_⟩
  cases hs : s.p
  simp [out,he,hg,hp,hs]

/-- Replace a profile closure by materialized sparse rows. -/
def snapshot (s : Run g Q flag c β) : {z : Run g Q flag c β // z = s} := by
  let p := snapshotProfile s
  have hp := p.property
  let z : Run g Q flag c β := ⟨s.f,p.val,by rw [hp]; exact s.support,
    by rw [hp]; exact s.budget,by rw [hp]; exact s.load,by rw [hp]; exact s.tight,
    by rw [hp]; exact s.frozen⟩
  refine ⟨z,?_⟩
  cases s
  simp_all [z]

end Cache

/-- The accounting run and its corresponding runtime histories. -/
structure State (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ) where
  run : Run g Q flag c β
  forest : RecordedForest g Q
  same : run.f = forest.f

namespace State

def initial (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ)
    (base : Q.Nonempty) (hc : ∀ e, 0 ≤ c e) (hb : ∀ v, 0 ≤ β v) :
    {u : State g Q flag c β // u.run.p = Profile.empty Q flag} := by
  let a := RecordedForest.initial g Q base
  let s : Run g Q flag c β := ⟨a.val.f,Profile.empty Q flag,fun _ _ => rfl,
    by simpa [Profile.empty,Profile.spent] using hb,
    by simpa [Profile.empty,Profile.load] using hc,by rw [a.property]; simp,
    fun _ hl => (lt_irrefl _ hl).elim⟩
  exact ⟨⟨s,a.val,rfl⟩,rfl⟩

variable (u : State g Q flag c β)

/-- The chosen merger is an actual state transition, retaining the
owner map and both children of the merger record. -/
def merge {e : E} (cross : ∃ A ∈ u.run.f.P, e ∈ g.cut A) (tight : c e = u.run.p.load g e) :
    {z : State g Q flag c β // z.run.potential < u.run.potential ∧ z.run.p = u.run.p} := by
  let a := u.forest.merge (e := e) (by rwa [← u.same])
  have hcard : a.val.f.P.card < u.run.f.P.card := by rw [u.same]; exact a.property.1
  have hfam : u.run.f.fam ⊆ a.val.f.fam := by rw [u.same]; exact a.property.2.1
  have hD : a.val.f.D ⊆ insert e u.run.f.D := by rw [u.same]; exact a.property.2.2
  have ht (i) (hi : i ∈ a.val.f.D) : c i = u.run.p.load g i := by
    rcases mem_insert.mp (hD hi) with rfl|h
    · exact tight
    · exact u.run.tight i h
  let s : Run g Q flag c β := ⟨a.val.f,u.run.p,fun C h => u.run.support C fun hh => h (hfam hh),
    u.run.budget,u.run.load,ht,u.run.frozen⟩
  refine ⟨⟨s,a.val,rfl⟩,?_,rfl⟩
  have hm : s.remaining = u.run.remaining := rfl
  rw [Run.potential,Run.potential,hm]
  exact Nat.add_lt_add_right hcard _

/-- The elapsed-time update does not change the recorded forest. -/
def advance (d : Rates u.run) (t : ℚ) (ht : 0 ≤ t)
    (b : ∀ v, u.run.p.spent v + t * d.q.spent v ≤ β v)
    (l : ∀ e, u.run.p.load g e + t * d.q.load g e ≤ c e) : State g Q flag c β :=
  ⟨d.advance t ht b l,u.forest,u.same⟩

/-- Snapshotting changes the representation, not the accounting state. -/
def materialize : {z : State g Q flag c β // z.run = u.run} := by
  let p := snapshot u.run
  exact ⟨⟨p.val,u.forest,(congrArg Run.f p.property).trans u.same⟩,p.property⟩

end State

/-- Compute the stopped growth directly; stop conditions are proved
from the absence of a moving resource. -/
def finishAt {s : Run g Q flag c β} (d : Rates s) (stop : ¬d.moving)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) : {z : Finished g Q flag c β //
      z.elapsed = s.p.elapsed ∧ z.grow = s.p.grow ∧ z.pay = s.p.pay ∧ z.f = s.f} := by
  refine ⟨s.finish ?_ ?_,rfl,rfl,rfl,rfl⟩
  · intro C hc hd
    refine s.exhaust hc fun v hv => (s.budget v).eq_or_lt.elim id fun hl => ?_
    exact (stop (.inl (d.q.payer _ (d.live C hc hd v hv hl) hd))).elim
  · intro hf
    obtain ⟨C,hc,hsub⟩ := s.f.base
    obtain ⟨v,hv⟩ := base
    have hit : ¬Disjoint C Q := fun h => disjoint_left.mp h (hsub hv) hv
    have hall : C = univ := by
      by_contra hn
      obtain ⟨e,he⟩ := conn C (s.f.nonempty C hc) hn
      exact stop (.inr ⟨e,d.q.load_pos g he (d.base hf C hc hit)⟩)
    subst C
    ext A
    constructor
    · intro ha
      obtain ⟨u,hu⟩ := s.f.nonempty _ ha
      exact mem_singleton.mpr (s.f.unique _ ha _ hc u hu (mem_univ u))
    intro ha
    rwa [mem_singleton.mp ha]

section Progress
open Growth.Next
variable {edges : List E} {vertices : List V} {u : State g Q flag c β}
variable {d : Rates u.run} {a : Next.Table V E}

/-- Realize a selected resource event as a deterministic state transition.
The row identifies the edge to merge (or the vertex whose budget ends). -/
def progress (h : Current d a) (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices)
    {i : E ⊕ V} {t : ℚ} (pick : (select c β a edges vertices).1 = some (i,t))
    {j : ℕ} (trail : Trail j u.run) :
    {z : State g Q flag c β // z.run.potential < u.run.potential ∧ Trail (j+1) z.run ∧
      ∃ ht : 0 ≤ t, z.run.p = u.run.p.add d.q t ht} := by
  have cert := h.least ce cv pick
  have trigger := cert.1
  have ok := cert.2.1
  if hz : t = 0 then
    have htight : ∃ e, i = .inl e ∧ Tight u.run e := by
      rcases trigger with ⟨_,e,he,ht⟩|⟨ht,_⟩
      · exact ⟨e,he,ht⟩
      · exact (ht.ne' hz).elim
    cases i with
    | inr v => exact False.elim (by obtain ⟨e,h,_⟩ := htight; cases h)
    | inl e =>
      have he : Tight u.run e := by
        obtain ⟨f,h,ht⟩ := htight
        exact (Sum.inl.inj h) ▸ ht
      let z := u.merge he.1 he.2
      refine ⟨z.val,z.property.1,.merge trail z.property.1 z.property.2 ⟨e,he⟩,by simp [hz],?_⟩
      rw [z.property.2]
      cases u.run.p
      simp [Profile.add,hz]
  else
    have ht : 0 < t := trigger.elim (fun h => (hz h.1).elim) And.left
    have hit : Binding d t i := trigger.elim (fun h => (hz h.1).elim) And.right
    let v := u.advance d t ht.le ok.1 ok.2
    have sub : v.run.remaining ⊆ u.run.remaining := by
      intro w hw
      have hl : (u.run.p.add d.q t ht.le).spent w < β w := (mem_filter.mp hw).2
      rw [Profile.spent_add] at hl
      exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (le_add_of_nonneg_right
        (mul_nonneg ht.le (d.q.spent_nonneg w))) hl⟩
    cases i with
    | inl e =>
      have he := hit.1
      have hbind := hit.2
      have tight : c e = v.run.p.load g e :=
        hbind.symm.trans (Profile.load_add _ _ _ _ ht.le e).symm
      let z := v.merge (d.cross he) tight
      have dec : z.val.run.potential < u.run.potential :=
        z.property.1.trans_le (Nat.add_le_add_left (card_le_card sub) u.run.f.P.card)
      exact ⟨z.val,dec,.advance trail dec d t ht.le z.property.2 (.inr ⟨e,he,hbind⟩),ht.le,z.property.2⟩
    | inr w =>
      have hv := hit.1
      have hbind := hit.2
      have hold : w ∈ u.run.remaining := mem_filter.mpr ⟨mem_univ _,
        lt_of_le_of_ne (u.run.budget w) fun hs => hv.ne' (sum_eq_zero fun C _ => d.save w hs C)⟩
      have hnew : w ∉ v.run.remaining := by
        intro hx
        have hh : (u.run.p.add d.q t ht.le).spent w < β w := (mem_filter.mp hx).2
        rw [Profile.spent_add,hbind] at hh
        exact lt_irrefl _ hh
      have dec : v.run.potential < u.run.potential :=
        Nat.add_lt_add_left (card_lt_card ⟨sub,fun hn => hnew (hn hold)⟩) u.run.f.P.card
      exact ⟨v,dec,.advance trail dec d t ht.le rfl (.inl ⟨w,hv,hbind⟩),ht.le,rfl⟩
end Progress

section Execute
open Growth.Next

/-- Actual completed output, retaining all merger trees. The execution
relation certifies the exact resource selections and inspection count. -/
structure Output (edges : List E) (vertices : List V) (u : State g Q flag c β) (j : ℕ) where
  finished : Finished g Q flag c β
  forest : RecordedForest g Q
  same : finished.f = forest.f
  k : ℕ
  inspections : ℕ
  execution : SparseExecution edges vertices j u.run k inspections finished

/-- Perform the sparse ordered growth, snapshotting all profile rows
between events. The existing decreasing potential proves termination. -/
def execute (edges : List E) (vertices : List V) (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (u : State g Q flag c β) (j : ℕ) (trail : Trail j u.run) :
    Output edges vertices u j := by
  let d := orderedRates u.run vertices cv
  let a := sparseTable d.val
  have cur : Current d.val a := sparse_current d.val
  match h : (select c β a edges vertices).1 with
  | none =>
    let f := finishAt d.val (cur.stop ce cv h).2 conn base
    exact ⟨f.val,u.forest,f.property.2.2.2.trans u.same,0,
      (select c β a edges vertices).2 + tableTerms u.run,
      .stop trail d.val d.property h f.property⟩
  | some (i,t) =>
    let z := progress cur ce cv h trail
    let z' := z.val.materialize
    have hr := z'.property
    have dec : z'.val.run.potential < u.run.potential := by rw [hr]; exact z.property.1
    have tr : Trail (j+1) z'.val.run := by rw [hr]; exact z.property.2.1
    have upd : ∃ ht : 0 ≤ t, z'.val.run.p = u.run.p.add d.val.q t ht := by rw [hr]; exact z.property.2.2
    let o := execute edges vertices ce cv conn base z'.val (j+1) tr
    exact ⟨o.finished,o.forest,o.same,o.k+1,
      (select c β a edges vertices).2 + tableTerms u.run + o.inspections,
      .step trail d.val d.property h dec upd o.execution⟩
termination_by u.run.potential
decreasing_by exact dec

/-- Run from the singleton/base partition without a growth oracle. -/
def full (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ)
    (edges : List E) (vertices : List V) (ce : ∀ e, e ∈ edges) (cv : ∀ v, v ∈ vertices)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty)
    (base : Q.Nonempty) (hc : ∀ e, 0 ≤ c e) (hb : ∀ v, 0 ≤ β v) :
    Σ u : State g Q flag c β, Output edges vertices u 0 :=
  let u := State.initial g Q flag c β base hc hb
  ⟨u.val,execute edges vertices ce cv conn base u.val 0 (.start u.val.run u.property)⟩

theorem Output.count {edges : List E} {vertices : List V} {u : State g Q flag c β} {j : ℕ}
    (o : Output edges vertices u j) :
    o.k ≤ 2 * Fintype.card V ∧ o.inspections ≤ (2*Fintype.card V+1) *
      (edges.length+vertices.length+tableCeiling V E) := by
  have hk := o.execution.count.1.trans u.run.count
  exact ⟨hk,o.execution.count.2.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _))⟩

end Execute
end PCTSP.ExecutableGrowthV8
