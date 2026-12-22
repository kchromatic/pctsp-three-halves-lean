module

public import Uniform.Frontier.LPOrder

@[expose] public section


/-!
The left side of the schedule feasibility system does not depend on
the selected branch or its numerical constants. Compute it once from
the portion table, including the identity block for the slack variables.
-/
namespace WTAP.Frontier.ScheduleData
open WTAP.Time Trimming

abbrev Address := ℕ × ℕ

def slots (r : Row) : List Slot :=
  [r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2]

def complement (a : Address) (s : Slot) := !(decide (a.2 ≤ s.1) && s.2.getD a.1 false)

def budget (x : Context) (r : Row) : Tape :=
  (x.2.2.flatMap fun q => List.replicate 4 (decide (r.1 = q.1))) ++
    List.replicate (addresses x).length false

def request (x : Context) (a : Address) : Tape :=
  (x.2.2.flatMap fun q => (slots q).map (complement a)) ++
    (addresses x).map fun b => decide (b = a)

def matrix (x : Context) : List Tape :=
  x.2.2.map (budget x) ++ (addresses x).map (request x)

variable (I : Input)
    (R : Schedule.Raw (Piece I) (Fin I.e) I.N)

theorem slots_spec (p : Piece I) :
    slots (Trimming.entry I p) = choices.map (slot I p) := rfl

theorem point_inj : Function.Injective (point I) := by
  intro u v h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

variable [DecidableEq (Piece I)]

theorem budget_spec (p : Piece I) :
    budget (context I.raw) (Trimming.entry I p) =
      (columns I).map (fun c => R.entry c (.inl p)) := by
  rw [budget,pieces_spec,addresses_spec,columns,both,List.map_append,List.map_map,List.map_map,
    List.product,List.map_flatMap,List.flatMap_map]
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro q _
    have h : decide ((Trimming.entry I p).1 = (Trimming.entry I q).1) = decide (p = q) := by
      exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq]; exact (tag_inj I).eq_iff)
    rw [h]
    rfl
  · simp [Function.comp_def,Schedule.Raw.entry]

variable (ht : R.stage = (table I).stage) (hs : R.seg = (table I).seg)
include ht hs

theorem complement_spec (a : Request I) (p : Piece I) (c : Price.Choice) :
    complement (point I a) (slot I p c) = R.entry (.inl (p,c)) (.inr a) := by
  apply Bool.eq_iff_iff.mpr
  rw [Schedule.Raw.entry,decide_eq_true_eq,ht,hs,complement,Bool.not_eq_true',Bool.eq_false_iff]
  rw [Ne,Bool.and_eq_true,decide_eq_true_eq,point,slot,mask_mem,Fin.le_def]

theorem request_spec (a : Request I) :
    request (context I.raw) (point I a) =
      (columns I).map (fun c => R.entry c (.inr a)) := by
  rw [request,pieces_spec,addresses_spec,columns,both,List.map_append,List.map_map,List.map_map,
    List.product,List.map_flatMap,List.flatMap_map,List.map_map]
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro q _
    rw [slots_spec,List.map_map,List.map_map]
    exact List.map_inj_left.mpr fun c _ => complement_spec I R ht hs a q c
  · apply List.map_inj_left.mpr
    intro b _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,Schedule.Raw.entry,decide_eq_true_eq,(point_inj I).eq_iff]

theorem matrix_spec : matrix (context I.raw) =
    (rows I).map fun r => (columns I).map fun c => R.entry c r := by
  rw [matrix,pieces_spec,addresses_spec,rows,both,List.map_append,List.map_map,List.map_map,
    List.map_map,List.map_map]
  exact congrArg₂ List.append
    (List.map_inj_left.mpr fun p _ => budget_spec I R p)
    (List.map_inj_left.mpr fun a _ => request_spec I R ht hs a)

#print axioms matrix_spec
end WTAP.Frontier.ScheduleData
