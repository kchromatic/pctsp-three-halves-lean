module

public import PCTSP.RuntimeMetricInputSpecV10
public import PCTSP.RuntimeStrictBudgetV9

@[expose] public section

/-! Collapse only zero-distance classes meeting the selected terminals.
The root is prioritized, ensuring that the metric route begins at the
actual depot. The oracle can compare its output with every fractional
subtour point; it needs the complete metric only, not a split vector. -/
namespace PCTSP.RuntimeMetricInput
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeInputV9
open Finset Model

def distance (z : Query) : ℚ := ((shortest z).getD (0,[])).1

theorem distance_time : ComputableInPolyTime distance queryEnc encRat :=
  (optionGetDWithInput shortest_time (const (0,[]))).fst'

abbrev HighInput := Input × Mask
abbrev highInputEnc := encProd RuntimeInputV9.inputEnc maskEnc
abbrev cityEnc := encList encUnary
abbrev assignEnc := encList (encProd encUnary encUnary)
abbrev MetricTape := List ℕ × List (List ℚ)
abbrev metricTapeEnc := encProd cityEnc (encList (encList encRat))

def highList (p : Input) (H : Mask) : List ℕ :=
  root p :: (List.range (n p)).filter
    (fun a => H.getD a false && decide (a ≠ root p))

theorem highList_time : ComputableInPolyTime (fun z : HighInput => highList z.1 z.2)
    highInputEnc cityEnc := by
  let z := id' (encIn := encProd highInputEnc encUnary)
  have f := listGetDWithInput z.fst'.snd' z.snd' false
  have t := bool_not.comp (z.snd'.decide_eq' (root_time.comp z.fst'.fst'))
  have l := filterWithInput (test := fun (x : HighInput) a => x.2.getD a false && decide (a ≠ root x.1))
    (range.comp (n_time.comp (fst _ _))) ((bool_and.comp (f.prod t)).of_enc_eq fun _ => by simp)
  exact (ComputableInPolyTime.cons encUnary).comp ((root_time.comp (fst _ _)).prod l)

/-- Give priority to the depot, then the natural order of high labels. -/
def representative (p : Input) (H : Mask) (a : ℕ) : ℕ :=
  ((highList p H).find? fun b => decide (distance (p,(a,b)) = 0)).getD a

theorem representative_time :
    ComputableInPolyTime (fun z : HighInput × ℕ => representative z.1.1 z.1.2 z.2)
      (encProd highInputEnc encUnary) encUnary := by
  let z := id' (encIn := encProd (encProd highInputEnc encUnary) encUnary)
  have l := highList_time.comp (fst highInputEnc encUnary)
  have d := distance_time.comp (z.fst'.fst'.fst'.prod (z.fst'.snd'.prod z.snd'))
  have found := findWithInput (test := fun (x : HighInput × ℕ) b => decide (distance (x.1.1,(x.2,b)) = 0))
    l (d.decide_eq' (const 0))
  exact optionGetDWithInput found (snd _ _)

def representatives (p : Input) (H : Mask) : List ℕ :=
  (highList p H).filter fun a => decide (representative p H a = a)

theorem representatives_time :
    ComputableInPolyTime (fun z : HighInput => representatives z.1 z.2) highInputEnc cityEnc := by
  exact filterWithInput (test := fun (x : HighInput) a => decide (representative x.1 x.2 a = a))
    highList_time (representative_time.decide_eq' (snd _ _))

def assignments (p : Input) (H : Mask) : List (ℕ × ℕ) :=
  (highList p H).map fun a => (representative p H a,a)

theorem assignments_time :
    ComputableInPolyTime (fun z : HighInput => assignments z.1 z.2) highInputEnc assignEnc := by
  exact mapWithInput highList_time (representative_time.prod (snd _ _))

def metricTape (p : Input) (H : Mask) : MetricTape :=
  let vs := representatives p H
  (vs,vs.map fun a => vs.map fun b => distance (p,(a,b)))

theorem metricTape_time :
    ComputableInPolyTime (fun z : HighInput => metricTape z.1 z.2) highInputEnc metricTapeEnc := by
  let z := id' (encIn := encProd (encProd highInputEnc encUnary) encUnary)
  have d := distance_time.comp (z.fst'.fst'.fst'.prod (z.fst'.snd'.prod z.snd'))
  have row := mapWithInput (f := fun (x : HighInput × ℕ) b => distance (x.1.1,(x.2,b))) (representatives_time.comp (fst highInputEnc encUnary)) d
  exact representatives_time.prod (mapWithInput (f := fun (x : HighInput) a => (representatives x.1 x.2).map fun b => distance (x.1,(a,b))) representatives_time row)

#print axioms representative_time
#print axioms metricTape_time
#print axioms assignments_time

section Typed
variable {V : Type} [DecidableEq V]
variable (d : V → V → ℚ) (vs : List V)

def typedRep (a : V) : V :=
  (vs.find? fun b => decide (d a b = 0)).getD a

def typedReps : List V :=
  vs.filter fun a => decide (typedRep d vs a = a)

theorem rep_zero (hm : Split.Metric d) {a : V} (ha : a ∈ vs) :
    typedRep d vs a ∈ vs ∧ d a (typedRep d vs a) = 0 := by
  have hh : (vs.find? (fun b => decide (d a b = 0))).isSome = true := by
    exact List.find?_isSome.mpr ⟨a,ha,by simp [hm.self]⟩
  unfold typedRep
  cases h : vs.find? (fun b => decide (d a b = 0)) with
  | none => simp [h] at hh
  | some b =>
    refine ⟨List.mem_of_find?_eq_some h,?_⟩
    exact of_decide_eq_true (List.find?_some (p := fun b => decide (d a b = 0)) h)

theorem zero_same (hm : Split.Metric d) {a b : V} (hab : d a b = 0) :
    ∀ x, d a x = d b x := by
  intro x
  have h1 := hm.tri a b x
  have h2 := hm.tri b a x
  rw [hm.symm b a,hab] at h2
  rw [hab] at h1
  linarith

theorem rep_same (hm : Split.Metric d) {a b : V} (hab : d a b = 0)
    (ha : a ∈ vs) (hb : b ∈ vs) : typedRep d vs a = typedRep d vs b := by
  have hf : (vs.find? fun x => decide (d a x = 0)) =
      (vs.find? fun x => decide (d b x = 0)) := by
    apply List.find?_congr rfl
    intro x _
    rw [zero_same d hm hab x]
  have hh : (vs.find? (fun x => decide (d a x = 0))).isSome = true :=
    List.find?_isSome.mpr ⟨a,ha,by simp [hm.self]⟩
  unfold typedRep
  rw [←hf]
  cases h : vs.find? (fun x => decide (d a x = 0)) <;> simp [h] at hh ⊢

theorem rep_in_reps (hm : Split.Metric d) {a : V} (ha : a ∈ vs) :
    typedRep d vs a ∈ typedReps d vs := by
  obtain ⟨hmv,hz⟩ := rep_zero d vs hm ha
  have heq := rep_same d vs hm hz ha hmv
  exact List.mem_filter.mpr ⟨hmv,by simp [←heq]⟩

theorem reps_positive (hm : Split.Metric d) {a b : V}
    (ha : a ∈ typedReps d vs) (hb : b ∈ typedReps d vs) (hab : a ≠ b) : 0 < d a b := by
  apply lt_of_le_of_ne (hm.nonneg _ _)
  intro h
  have ha' := List.mem_filter.mp ha
  have hb' := List.mem_filter.mp hb
  have heq := rep_same d vs hm h.symm ha'.1 hb'.1
  rw [of_decide_eq_true ha'.2,of_decide_eq_true hb'.2] at heq
  exact hab heq

theorem root_repr (hm : Split.Metric d) (r : V) (tail : List V) :
    typedRep d (r::tail) r = r := by
  simp [typedRep,List.find?_cons,hm.self]

theorem root_reps (hm : Split.Metric d) (r : V) (tail : List V) :
    (typedReps d (r::tail)).head? = some r := by
  simp [typedReps,root_repr d hm,List.filter_cons]

end Typed

section Graph
variable (p : Input) (hp : RuntimeInputV9.Valid p)
local notation "V" => Fin (n p)
local notation "E" => Fin (m p)
local notation "g" => typedGraph p hp
local notation "r" => typedRoot p hp
local notation "c" => typedCost p
local notation "Hmask" => mask (Equiv.refl V)

def highOrder (H : Finset V) : List V :=
  r :: (List.finRange (n p)).filter fun a => decide (a ∈ H ∧ a ≠ r)

theorem highOrder_mem (H : Finset V) (hr : r ∈ H) (a : V) :
    a ∈ highOrder p hp H ↔ a ∈ H := by
  simp only [highOrder,List.mem_cons,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · intro h
    rcases h with rfl|h
    · exact hr
    · exact h.1
  · intro h
    by_cases ha : a = r
    · exact Or.inl ha
    · exact Or.inr ⟨h,ha⟩

theorem highOrder_nodup (H : Finset V) : (highOrder p hp H).Nodup := by
  rw [highOrder,List.nodup_cons]
  refine ⟨?_,(List.nodup_finRange _).filter _⟩
  simp

theorem highList_pack (H : Finset V) :
    highList p (Hmask H) = (highOrder p hp H).map Fin.val := by
  have h : List.range (n p) = (List.finRange (n p)).map Fin.val := by
    simpa [List.ofFn_eq_map] using (RuntimeInputV9.mapRange_eq_ofFn (n p) id)
  rw [highList,highOrder,List.map_cons,h,List.filter_map]
  congr 2
  apply List.filter_congr
  intro a _
  have hh := mask_get (Equiv.refl V) H a
  change (Hmask H).getD a.val false = decide (a ∈ H) at hh
  simp only [Function.comp_apply,hh,Bool.and_eq_true,decide_eq_true_eq,← Fin.ext_iff]
  rfl

variable (d : Fin (n p) → Fin (n p) → ℚ)
variable (hd : ∀ a b : Fin (n p), distance (p,(a.val,b.val)) = d a b)

include hp hd in
theorem representative_pack (H : Finset V) (a : V) :
    representative p (Hmask H) a.val =
      (typedRep d (highOrder p hp H) a).val := by
  unfold representative typedRep
  rw [highList_pack p hp,List.find?_map]
  have he : ((fun b => decide (distance (p,(a.val,b)) = 0)) ∘ Fin.val) =
      fun b : V => decide (d a b = 0) := by
    funext b
    simp [hd]
  rw [he,Option.getD_map]

include hp hd in
theorem representatives_pack (H : Finset V) :
    representatives p (Hmask H) = (typedReps d (highOrder p hp H)).map Fin.val := by
  unfold representatives typedReps
  rw [highList_pack p hp,List.filter_map]
  congr 1
  apply List.filter_congr
  intro a _
  simp only [Function.comp_apply,representative_pack p hp d hd H,Fin.val_inj]

include hp hd in
theorem assignments_pack (H : Finset V) :
    assignments p (Hmask H) =
      ((highOrder p hp H).map (fun a => (typedRep d (highOrder p hp H) a,a))).map
        (fun ab => (ab.1.val,ab.2.val)) := by
  unfold assignments
  rw [highList_pack p hp,List.map_map,List.map_map]
  apply List.map_congr_left
  intro a _
  simp [Function.comp_def,representative_pack p hp d hd H]

include hp hd in
theorem metricTape_pack (H : Finset V) :
    let vs := typedReps d (highOrder p hp H)
    metricTape p (Hmask H) = (vs.map Fin.val,vs.map fun a => vs.map fun b => d a b) := by
  unfold metricTape
  rw [representatives_pack p hp d hd H]
  dsimp only
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,List.map_map]
  apply List.map_congr_left
  intro b _
  exact hd a b

include hd in
/-- All data required for the native graph-to-ordinary-metric bridge. The
metric graph is positive on the representative list, and every original
high vertex is paired with an actually listed representative at distance
zero in both directions. -/
theorem compress_refines (hm : Split.Metric d) (H : Finset V) (hr : r ∈ H) :
    ∃ (vs : List V) (as : List (V × V)),
      vs.Nodup ∧ vs.head? = some r ∧ (∀ a ∈ vs, a ∈ H) ∧
      (∀ a ∈ vs, ∀ b ∈ vs, a ≠ b → 0 < d a b) ∧
      (∀ ab ∈ as, d ab.1 ab.2 = 0 ∧ d ab.2 ab.1 = 0) ∧
      (∀ b ∈ H, ∃ a ∈ vs, (a,b) ∈ as) ∧
      metricTape p (Hmask H) = (vs.map Fin.val,vs.map fun a => vs.map fun b => d a b) ∧
      assignments p (Hmask H) = as.map (fun ab => (ab.1.val,ab.2.val)) := by
  let order := highOrder p hp H
  let vs := typedReps d order
  let as := order.map fun a => (typedRep d order a,a)
  refine ⟨vs,as,(highOrder_nodup p hp H).filter _,root_reps d hm r _,?_,?_,?_,?_,?_,?_⟩
  · intro a ha
    exact (highOrder_mem p hp H hr a).mp (List.mem_filter.mp ha).1
  · intro a ha b hb hab
    exact reps_positive d order hm ha hb hab
  · intro ab hab
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hab
    have hz := (rep_zero d order hm ha).2
    exact ⟨(hm.symm _ _).trans hz,hz⟩
  · intro b hb
    have hb' := (highOrder_mem p hp H hr b).mpr hb
    exact ⟨typedRep d order b,rep_in_reps d order hm hb',List.mem_map.mpr ⟨b,hb',rfl⟩⟩
  · exact metricTape_pack p hp d hd H
  · exact assignments_pack p hp d hd H

end Graph
#print axioms compress_refines
end PCTSP.RuntimeMetricInput
