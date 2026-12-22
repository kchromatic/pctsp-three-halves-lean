module

public import PCTSP.RoutingListsV13
public import PCTSP.RoutingPhiV13

@[expose] public section

/-! Testing a bounded list of pairs against a terminal set, an even set,
and a family of terminal groups. We only enumerate words of length at most
twice the fixed pair bound. No powerset of the input vertex set is used. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

abbrev TermData := List ℕ × List ℕ × Bs
abbrev termEnc := encProd citiesEnc (encProd citiesEnc encB)

def labels {N : ℕ} (X : Finset (Fin N)) := (X.sort (· ≤ ·)).map Fin.val

def terminals {N : ℕ} (I T : Finset (Fin N)) (P : Finset (Finset (Fin N))) : TermData :=
  (labels I,labels T,(P.image labels).sort (· ≤ ·))

def ends (ps : Es) := ps.map Prod.fst ++ ps.map Prod.snd
def insideBoth (a : List ℕ) (e : E) :=
  decide (decide (e.1 ∈ a) = decide (e.2 ∈ a))
def groupTest (a c : List ℕ) :=
  (c.product c).all (insideBoth a)
def cutTest (t : TermData) (ps : Es) (a : List ℕ) :=
  decide ((ps.filter fun e => !(insideBoth a e)).length % 2 =
    (t.2.1.filter fun v => decide (v ∈ a)).length % 2) &&
  (!(ps.all (insideBoth a)) ||
    ((a.isEmpty || t.1.any fun v => decide (v ∈ a)) && t.2.2.all (groupTest a)))
def accepts (w : ℕ) (t : TermData) (ps : Es) :=
  (t.1.all fun v => decide (v ∈ ends ps)) &&
  (words (ends ps) (2*w)).all (cutTest t ps)

theorem ends_time : ComputableInPolyTime ends encEs citiesEnc :=
  (listAppend _).comp ((map (fst _ _)).prod (map (snd _ _)))

theorem inside_time : ComputableInPolyTime
    (fun z : List ℕ × E => insideBoth z.1 z.2) (encProd citiesEnc encE) encBool := by
  let z := id' (encIn := encProd citiesEnc encE)
  exact decide_eq' (decide_mem z.fst' z.snd'.fst') (decide_mem z.fst' z.snd'.snd')

theorem group_time : ComputableInPolyTime
    (fun z : List ℕ × List ℕ => groupTest z.1 z.2) (encProd citiesEnc citiesEnc) encBool :=
  allWith inside_time (fst _ _) (cross (snd _ _) (snd _ _))

theorem cut_time : ComputableInPolyTime
    (fun z : (TermData × Es) × List ℕ => cutTest z.1.1 z.1.2 z.2)
    (encProd (encProd termEnc encEs) citiesEnc) encBool := by
  let z := id' (encIn := encProd (encProd termEnc encEs) citiesEnc)
  let t := z.fst'.fst'
  let a := z.snd'
  let m := id' (encIn := encProd citiesEnc encUnary)
  let hv := decide_mem m.fst' m.snd'
  let c := keep z.fst'.snd' (bool_not.comp (inside_time.comp
    ((a.comp (fst _ encE)).prod (snd _ encE))))
  let d := keep t.snd'.fst' (hv.comp ((a.comp (fst _ encUnary)).prod (snd _ encUnary)))
  let hc := unary_mod' ((length_list _).comp c) (const 2)
  let hd := unary_mod' ((length_list _).comp d) (const 2)
  let stable := allWith inside_time a z.fst'.snd'
  let meet := bool_or' ((listIsEmpty' _).comp a) (anyWith hv a t.fst')
  exact bool_and' (decide_eq' hc hd) (bool_or' (bool_not.comp stable)
    (bool_and' meet (allWith group_time a t.snd'.snd')))

theorem accepts_time (w : ℕ) : ComputableInPolyTime
    (fun z : TermData × Es => accepts w z.1 z.2) (encProd termEnc encEs) encBool := by
  let z := id' (encIn := encProd termEnc encEs)
  let h := ends_time.comp z.snd'
  let m := id' (encIn := encProd citiesEnc encUnary)
  exact bool_and' (allWith (decide_mem m.fst' m.snd') h z.fst'.fst')
    (allWith cut_time id' ((words_time _ (2*w)).comp h))

variable {N w : ℕ} {I T A : Finset (Fin N)} {P : Finset (Finset (Fin N))}
variable {ps : List (Fin N × Fin N)}

theorem mem_labels (x : Fin N) (A : Finset (Fin N)) :
    x.val ∈ labels A ↔ x ∈ A := by
  simp [labels,List.mem_map,Fin.val_inj]

theorem mem_ends (x : Fin N) :
    x.val ∈ ends (demands ps) ↔ x ∈ pins ps := by
  induction ps with
  | nil => simp [ends,demands,pins]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [ends,demands,List.map_cons,List.mem_append,List.mem_cons,edge,pins,
      Finset.mem_insert,Fin.val_inj] at ih ⊢
    tauto

theorem mem_ends_val {x : ℕ} (h : x ∈ ends (demands ps)) :
    ∃ a : Fin N, a ∈ pins ps ∧ a.val = x := by
  obtain ⟨a,ha⟩ : ∃ a : Fin N, a.val = x := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      exact ⟨v.1,rfl⟩
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      exact ⟨v.2,rfl⟩
  subst x
  exact ⟨a,(mem_ends a).mp h,rfl⟩

theorem word_letters {α : Type} {xs ys : List α} (hy : ys ∈ words xs w) :
    ∀ x ∈ ys, x ∈ xs := by
  induction w generalizing ys with
  | zero => simp [words] at hy; simp [hy]
  | succ w ih =>
    rw [words] at hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨zs,hz,rfl⟩ := List.mem_map.mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ha
    exact ih hz x hx

theorem word_of_letters {α : Type} {xs ys : List α}
    (hm : ∀ x ∈ ys, x ∈ xs) (hl : ys.length ≤ w) : ys ∈ words xs w := by
  induction w generalizing ys with
  | zero => simp at hl; simp [hl,words]
  | succ w ih =>
    cases ys with
    | nil => simp [words]
    | cons x ys =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,hm x (by simp),
        List.mem_map.mpr ⟨ys,ih (fun a ha => hm a (List.mem_cons_of_mem _ ha)) (by simpa using hl),rfl⟩⟩)

theorem card_pins (ps : List (Fin N × Fin N)) : (pins ps).card ≤ 2*ps.length := by
  induction ps with
  | nil => simp [pins]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    rw [pins,List.length_cons]
    have h := Finset.card_insert_le a (insert b (pins ps))
    have h' := Finset.card_insert_le b (pins ps)
    omega

variable {a : List ℕ}

theorem inside_iff (ha : ∀ x : Fin N, x.val ∈ a ↔ x ∈ A) (e : Fin N × Fin N) :
    insideBoth a (edge e) = true ↔ (e.1 ∈ A ↔ e.2 ∈ A) := by
  rw [insideBoth,decide_eq_true_eq,Bool.eq_iff_iff]
  simp [edge,ha]

theorem crossings (ha : ∀ x : Fin N, x.val ∈ a ↔ x ∈ A) (ps : List (Fin N × Fin N)) :
    ((demands ps).filter fun e => !(insideBoth a e)).length =
      crossCount A (directAnswer ps).used := by
  induction ps with
  | nil => simp [demands,crossCount,directAnswer,emptyAnswer]
  | cons e ps ih =>
    obtain ⟨x,y⟩ := e
    rw [show demands ((x,y)::ps) = edge (x,y) :: demands ps from rfl, List.filter_cons,
      directAnswer,cross_add]
    have he : crossCount A (unitEdge (x,y)) = if (x,y) ∈ (pairs _).cut A then 1 else 0 := by
      simp [crossCount,unitEdge]
    have hr : (x,y) ∈ (pairs (Fin N)).cut A ↔ (x ∈ A ∧ y ∉ A ∨ y ∈ A ∧ x ∉ A) := by
      exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    rw [he]
    simp [insideBoth] at ih
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp [insideBoth,edge,ha,hr,hx,hy,ih,Nat.add_comm]

theorem cut_iff (ha : ∀ x : Fin N, x.val ∈ a ↔ x ∈ A)
    (hl : a.isEmpty = true ↔ A = ∅) :
    cutTest (terminals I T P) (demands ps) a = true ↔
      crossCount A (directAnswer ps).used % 2 = (T ∩ A).card % 2 ∧
      (Stable ps A → (A ∩ I = ∅ → A = ∅) ∧ ∀ D ∈ P, SameSide A D) := by
  have hn : ((labels T).filter fun v => decide (v ∈ a)).length = (T ∩ A).card := by
    rw [labels,List.filter_map,List.length_map]
    have hx : (T.sort (· ≤ ·)).filter (fun v => decide (v.val ∈ a)) = (T.sort (· ≤ ·)).filter (fun v => decide (v ∈ A)) := by
      apply List.filter_congr
      intro x _
      simp [ha]
    change ((T.sort (· ≤ ·)).filter (fun v => decide (v.val ∈ a))).length = _
    rw [hx,← List.toFinset_card_of_nodup ((T.sort_nodup (· ≤ ·)).filter _)]
    congr 1
    ext x
    simp
  have hs : (demands ps).all (insideBoth a) = true ↔ Stable ps A := by
    simp [demands,List.all_eq_true,inside_iff ha,Stable]
  have hg : ((P.image labels).sort (· ≤ ·)).all (groupTest a) = true ↔ ∀ D ∈ P, SameSide A D := by
    have hh (x y : Fin N) : insideBoth a (x.val,y.val) = true ↔ (x ∈ A ↔ y ∈ A) :=
      inside_iff ha (x,y)
    simp [groupTest,List.all_eq_true,labels,hh,SameSide,Prod.forall]
    exact ⟨fun h D hD x hx y hy => h D hD x y hx hy, fun h D hD x y hx hy => h D hD x hx y hy⟩
  have hm : (labels I).any (fun v => decide (v ∈ a)) = true ↔ A ∩ I ≠ ∅ := by
    simp only [labels,List.any_eq_true,List.mem_map,Finset.mem_sort,decide_eq_true_eq]
    rw [Finset.ne_empty_iff_nonempty]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
      exact ⟨x,Finset.mem_inter.mpr ⟨(ha x).mp h,hx⟩⟩
    · rintro ⟨x,hx⟩
      obtain ⟨h,h'⟩ := Finset.mem_inter.mp hx
      exact ⟨x.val,⟨x,h',rfl⟩,(ha x).mpr h⟩
  have hs' : (demands ps).all (insideBoth a) = false ↔ ¬Stable ps A := by
    rw [← hs]; cases (demands ps).all (insideBoth a) <;> simp
  simp only [cutTest,terminals,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,crossings ha,hn,hs',hg,hl,hm]
  tauto

theorem accepts_iff (hl : ps.length ≤ w) :
    accepts w (terminals I T P) (demands ps) = true ↔ Pattern I T P ps := by
  have hi : (labels I).all (fun v => decide (v ∈ ends (demands ps))) = true ↔ I ⊆ pins ps := by
    simp [labels,List.all_eq_true,mem_ends,Finset.subset_iff]
  simp only [accepts,terminals,Bool.and_eq_true,hi,List.all_eq_true,Pattern]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h A hA
    have hsub := Finset.mem_powerset.mp hA
    have hmem : labels A ∈ words (ends (demands ps)) (2*w) := by
      apply word_of_letters
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        exact (mem_ends _).mpr (hsub (by simpa using hy))
      simpa [labels] using (Finset.card_le_card hsub).trans ((card_pins ps).trans (Nat.mul_le_mul_left 2 hl))
    exact (cut_iff (A := A) (fun x => mem_labels x A) (by rw [List.isEmpty_iff, ← List.length_eq_zero_iff]; simp [labels])).mp (h _ hmem)
  · intro h a ha
    let A := (pins ps).filter fun x => x.val ∈ a
    have eq (x : Fin N) : x.val ∈ a ↔ x ∈ A := by
      simp only [A,Finset.mem_filter]
      exact ⟨fun hx => ⟨(mem_ends x).mp (word_letters ha _ hx),hx⟩,And.right⟩
    have hh : a.isEmpty = true ↔ A = ∅ := by
      rw [List.isEmpty_iff]
      constructor
      · intro he
        ext x
        simp [← eq,he]
      · intro he
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨y,_,rfl⟩ := mem_ends_val (word_letters ha _ hx)
        simpa [he] using (eq y).mp hx
    exact (cut_iff eq hh).mpr (h A (Finset.mem_powerset.mpr (Finset.filter_subset _ _)))

end PCTSP.RoutingReduction.Tape
