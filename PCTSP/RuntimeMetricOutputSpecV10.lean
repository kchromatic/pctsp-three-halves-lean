module

public import PCTSP.RuntimeMetricOutputV10

@[expose] public section

namespace PCTSP.RuntimeMetricOutput
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

section Typed
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (c : E → ℚ)
local notation "finish" => ExecutableEulerV8.finish
local notation "visits" => ExecutableEulerV8.visits
local notation "valid" => ExecutableEulerV8.Valid g

/-- Travel only; vertex prizes are assessed after restoration via visits. -/
def travel (r : (ExecutableEulerV8.Route V E)) : ℚ := cost c (Model.counts (ExecutableEulerV8.counts r))

theorem travel_append (r s : (ExecutableEulerV8.Route V E)) : travel c (r ++ s) = travel c r + travel c s := by
  rw [travel,ExecutableEulerV8.counts_append]
  simp [travel,cost,Model.counts,mul_add,sum_add_distrib]

@[simp] theorem travel_nil : travel c ([] : (ExecutableEulerV8.Route V E)) = 0 := by
  simp [travel,cost,Model.counts,ExecutableEulerV8.counts]

/-- Certified original route segment, including exact travel cost. -/
structure Segment (a b : V) (r : (ExecutableEulerV8.Route V E)) (l : ℚ) : Prop where
  adj : valid a r
  last : finish a r = b
  eq_cost : travel c r = l

theorem Segment.nil (a : V) : Segment g c a a [] 0 := ⟨trivial,rfl,travel_nil c⟩

theorem Segment.append {a b d : V} {p q : (ExecutableEulerV8.Route V E)} {u w : ℚ}
    (hp : Segment g c a b p u) (hq : Segment g c b d q w) :
    Segment g c a d (p ++ q) (u+w) := by
  refine ⟨ExecutableEulerV8.valid_append a p q hp.adj (by rw [hp.last]; exact hq.adj), ?_, ?_⟩
  · rw [ExecutableEulerV8.finish_append,hp.last,hq.last]
  · rw [travel_append,hp.eq_cost,hq.eq_cost]

variable (P : V → V → (ExecutableEulerV8.Route V E)) (as : List (V × V))

def typedExcursion (a : V) (b : V × V) : (ExecutableEulerV8.Route V E) :=
  if b.1 = a then P a b.2 ++ P b.2 a else []

def typedDetours (a : V) : (ExecutableEulerV8.Route V E) := as.flatMap (typedExcursion P a)

def typedTail : V → List V → (ExecutableEulerV8.Route V E)
  | _, [] => []
  | a, b::bs => P a b ++ typedDetours P as b ++ typedTail b bs

def typedExpand (a : V) (bs : List V) : (ExecutableEulerV8.Route V E) := typedDetours P as a ++ typedTail P as a bs

/-- Ordered arrival list determines terminal and total metric travel. -/
def lastCity : V → List V → V
  | a, [] => a
  | _, b::bs => lastCity b bs

def metricTravel (d : V → V → ℚ) : V → List V → ℚ
  | _, [] => 0
  | a, b::bs => d a b + metricTravel d b bs

variable {g c P as} {d : V → V → ℚ}
variable (hp : ∀ a b, Segment g c a b (P a b) (d a b))
variable (hz : ∀ ab ∈ as, d ab.1 ab.2 = 0 ∧ d ab.2 ab.1 = 0)

include hp hz

/-- Every excursion is valid closed and zero cost; together they visit
all designated high vertices represented by the given city. -/
theorem typedDetours_spec (a : V) :
    Segment g c a a (typedDetours P as a) 0 ∧
      ∀ b, (a,b) ∈ as → b ∈ visits a (typedDetours P as a) := by
  induction as with
  | nil => exact ⟨Segment.nil g c a,by simp⟩
  | cons x xs ih =>
    have hz' : ∀ ab ∈ xs, d ab.1 ab.2 = 0 ∧ d ab.2 ab.1 = 0 :=
      fun b hb => hz b (List.mem_cons_of_mem _ hb)
    obtain ⟨ht,hvisit⟩ := ih hz'
    have z := hz x (by simp)
    by_cases h : x.1 = a
    · have hloop : Segment g c a a (P a x.2 ++ P x.2 a) 0 := by
        have e1 : d a x.2 = 0 := h ▸ z.1
        have e2 : d x.2 a = 0 := h ▸ z.2
        simpa [e1,e2] using Segment.append g c (hp a x.2) (hp x.2 a)
      have e : typedDetours P (x::xs) a = (P a x.2 ++ P x.2 a) ++ typedDetours P xs a := by
        simp [typedDetours,typedExcursion,h]
      rw [e]
      refine ⟨by simpa using Segment.append g c hloop ht,?_⟩
      intro b hb
      rw [ExecutableEulerV8.visits_append,hloop.last]
      rcases List.mem_cons.mp hb with he | hb'
      · rw [ExecutableEulerV8.visits_append,(hp a x.2).last]
        exact mem_union_left _ (mem_union_right _ (by have q : b = x.2 := congrArg Prod.snd he; rw [q]; exact ExecutableEulerV8.start_mem x.2 (P x.2 a)))
      · exact mem_union_right _ (hvisit b hb')
    · have e : typedDetours P (x::xs) a = typedDetours P xs a := by
        simp [typedDetours,typedExcursion,h]
      rw [e]
      refine ⟨ht,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with he | hb'
      · exact False.elim (h ((congrArg Prod.fst he).symm))
      · exact hvisit b hb'

/-- For every leg, arrival excursions are at the correct vertex and do
not change the route's length. This proves correctness of the flattened
list of segments, not merely existence of some short route. -/
theorem typedTail_spec (a : V) (bs : List V) :
    Segment g c a (lastCity a bs) (typedTail P as a bs) (metricTravel d a bs) ∧
      ∀ u ∈ bs, ∀ b, (u,b) ∈ as → b ∈ visits a (typedTail P as a bs) := by
  induction bs generalizing a with
  | nil => exact ⟨Segment.nil g c a,by simp⟩
  | cons u us ih =>
    obtain ⟨hs,hv⟩ := typedDetours_spec hp hz u
    obtain ⟨ht,hvis⟩ := ih u
    have fst := Segment.append g c (hp a u) hs
    rw [typedTail,lastCity,metricTravel]
    refine ⟨by simpa using Segment.append g c fst ht,?_⟩
    intro w hw b hb
    rw [ExecutableEulerV8.visits_append,fst.last]
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [ExecutableEulerV8.visits_append,(hp a w).last]
      exact mem_union_left _ (mem_union_right _ (hv b hb))
    · exact mem_union_right _ (hvis w hw b hb)

/-- Expanded metric tour visits every high vertex whose representative
appears in the list of visited cities (including the starting city). -/
theorem typedExpand_spec (a : V) (bs : List V) :
    Segment g c a (lastCity a bs) (typedExpand P as a bs) (metricTravel d a bs) ∧
      ∀ u ∈ a::bs, ∀ b, (u,b) ∈ as → b ∈ visits a (typedExpand P as a bs) := by
  obtain ⟨hs,hvis⟩ := typedDetours_spec hp hz a
  obtain ⟨ht,hv⟩ := typedTail_spec hp hz a bs
  rw [typedExpand]
  refine ⟨by simpa using Segment.append g c hs ht,?_⟩
  intro u hu b hb
  rw [ExecutableEulerV8.visits_append,hs.last]
  rcases List.mem_cons.mp hu with rfl | hu
  · exact mem_union_left _ (hvis b hb)
  · exact mem_union_right _ (hv u hu b hb)

end Typed

section Raw
variable (p : Input) (h : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "c" => RuntimeInputV9.typedCost p
local notation "v" => Equiv.refl V
local notation "k" => Equiv.refl E

def packAssignment (as : List (V × V)) : Assignment := as.map fun ab => (ab.1.val,ab.2.val)
def packCities (bs : List V) : Cities := bs.map Fin.val

/-- The path computation returns an exact encoded route for every pair.
This is the actual interface to the shortest path algorithm. -/
structure PathTable (sp : Search) (d : V → V → ℚ) (P : V → V → ExecutableEulerV8.Route V E) : Prop where
  packed : ∀ a b, sp (p,(a.val,b.val)) = some (d a b,RuntimeEuler.packRoute v k (P a b))
  segment : ∀ a b, Segment g c a b (P a b) (d a b)

/-- Convert an independently certified pointwise shortest-path result to
the uniform path table used by the expansion proof. -/
theorem pathTable_of_pointwise (sp : Search) (d : V → V → ℚ)
    (hp : ∀ a b : V, ∃ t : ExecutableEulerV8.Route V E,
      sp (p,(a.val,b.val)) = some (d a b,RuntimeEuler.packRoute v k t) ∧
      Segment g c a b t (d a b)) :
    ∃ P, PathTable p h sp d P := by
  choose P hP hs using hp
  exact ⟨P,⟨hP,hs⟩⟩

variable {p h} {sp : Search} {d : Fin (RuntimeInputV9.n p) → Fin (RuntimeInputV9.n p) → ℚ} {P : Fin (RuntimeInputV9.n p) → Fin (RuntimeInputV9.n p) → ExecutableEulerV8.Route (Fin (RuntimeInputV9.n p)) (Fin (RuntimeInputV9.m p))}
variable (ht : PathTable p h sp d P)

include ht

theorem path_pack (a b : V) : path sp p a.val b.val = RuntimeEuler.packRoute v k (P a b) := by
  rw [path,ht.packed]
  rfl

theorem detours_pack (as : List (V × V)) (a : V) :
    detours sp p (packAssignment p as) a.val = RuntimeEuler.packRoute v k (typedDetours P as a) := by
  induction as with
  | nil => rfl
  | cons ab as ih =>
    have he : detours sp p (packAssignment p (ab::as)) a.val =
        excursion sp p a.val (ab.1.val,ab.2.val) ++ detours sp p (packAssignment p as) a.val := rfl
    have he' : typedDetours P (ab::as) a = typedExcursion P a ab ++ typedDetours P as a := rfl
    rw [he,he',ih]
    unfold excursion typedExcursion
    by_cases h : ab.1 = a
    · simp [h,path_pack ht,RuntimeEuler.packRoute]
    · have h' : ab.1.val ≠ a.val := fun he => h (Fin.val_injective he)
      simp [h,h',RuntimeEuler.packRoute]

theorem tail_pack (as : List (V × V)) (a : V) (bs : List V) :
    (List.zip (a.val::packCities p bs) (packCities p bs)).flatMap
      (leg sp p (packAssignment p as)) = RuntimeEuler.packRoute v k (typedTail P as a bs) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have he : (List.zip (a.val::packCities p (b::bs)) (packCities p (b::bs))).flatMap
        (leg sp p (packAssignment p as)) =
        leg sp p (packAssignment p as) (a.val,b.val) ++
          ((List.zip (b.val::packCities p bs) (packCities p bs)).flatMap
            (leg sp p (packAssignment p as))) := rfl
    rw [he,ih,typedTail,leg,path_pack ht,detours_pack ht]
    simp [RuntimeEuler.packRoute]

theorem expand_pack (as : List (V × V)) (bs : List V) :
    expand sp p (packAssignment p as) (packCities p bs) =
      RuntimeEuler.packRoute v k (typedExpand P as r bs) := by
  unfold expand typedExpand
  have hr : (r).val = RuntimeInputV9.root p := rfl
  rw [← hr]
  dsimp only
  rw [detours_pack ht,tail_pack ht]
  simp [RuntimeEuler.packRoute]

omit ht

theorem visit_pack_aux (a j : V) (t : ExecutableEulerV8.Route V E) :
    (decide (j.val = a.val) || (RuntimeEuler.packRoute v k t).any (fun b => decide (b.2 = j.val))) =
      decide (j ∈ ExecutableEulerV8.visits a t) := by
  induction t generalizing a with
  | nil => simp [RuntimeEuler.packRoute,ExecutableEulerV8.visits,Fin.val_inj]
  | cons e t ih =>
    rcases e with ⟨i,b⟩
    have e₁ : RuntimeEuler.packRoute v k ((i,b)::t) = (i.val,b.val)::RuntimeEuler.packRoute v k t := rfl
    rw [e₁,List.any_cons,ExecutableEulerV8.visits]
    have heq : decide (b.val = j.val) = decide (j.val = b.val) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact eq_comm
    rw [heq,ih b]
    simp [Fin.val_inj]

theorem visit_pack (j : V) (t : ExecutableEulerV8.Route V E) :
    visit p (RuntimeEuler.packRoute v k t) j.val = decide (j ∈ ExecutableEulerV8.visits r t) :=
  visit_pack_aux (p := p) r j t

theorem output_pack (t : ExecutableEulerV8.Route V E) :
    output p (RuntimeEuler.packRoute v k t) =
      (true,(mask v (ExecutableEulerV8.visits r t),
        (RuntimeEuler.packN k (ExecutableEulerV8.counts t),RuntimeEuler.packRoute v k t))) := by
  unfold output mask RuntimeEuler.packN
  congr 2
  · apply WTAP.Frontier.Codec.tabulate
    intro j
    exact visit_pack (p := p) (h := h) j t
  · congr 1
    apply WTAP.Frontier.Codec.tabulate
    intro i
    exact RuntimeEuler.used_spec v k t i

include ht
/-- Actual encoded lifted candidate is a valid closed route that covers
all the designated high vertices; travel exactly equals metric travel. -/
theorem lift_spec (as : List (V × V)) (bs : List V) (H : Finset V)
    (hz : ∀ ab ∈ as, d ab.1 ab.2 = 0 ∧ d ab.2 ab.1 = 0)
    (hclosed : lastCity r bs = r)
    (hcover : ∀ b ∈ H, ∃ a ∈ r::bs, (a,b) ∈ as) :
    ∃ W n route,
      RuntimeStrictBudget.RouteOutput p h (lift sp p (packAssignment p as) (packCities p bs)) W n route ∧
      H ⊆ W ∧ cost c (Model.counts n) = metricTravel d r bs := by
  obtain ⟨hs,hv⟩ := typedExpand_spec ht.segment hz r bs
  let t := typedExpand P as r bs
  refine ⟨ExecutableEulerV8.visits r t,ExecutableEulerV8.counts t,t,?_,?_,hs.eq_cost⟩
  · refine ⟨?_,hs.adj,hs.last.trans hclosed,rfl,rfl⟩
    rw [lift,expand_pack ht,output_pack (p := p) (h := h)]
  · intro b hb
    obtain ⟨a,ha,hab⟩ := hcover b hb
    exact hv a ha b hab

end Raw

#print axioms lift_spec

end PCTSP.RuntimeMetricOutput
