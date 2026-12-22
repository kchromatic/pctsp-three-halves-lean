module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeOddCutV8
public import PCTSP.ExecutableEulerV8

@[expose] public section

/-! The encoded Euler decoder uses unary vertex/edge labels and
unary fuel. Its output is a list of edge/arrival-vertex pairs. -/
namespace PCTSP.RuntimeEuler
set_option maxHeartbeats 1500000
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow

abbrev Arc := ℕ × ℕ
abbrev Route := List Arc
abbrev arcEnc := encProd encUnary encUnary
abbrev routeEnc := encList arcEnc
abbrev multiplicityEnc := encList encUnary
abbrev NextInput := Net × (List ℕ × ℕ)
abbrev nextInputEnc := encProd netEnc (encProd multiplicityEnc encUnary)

/-- Search the labelled edge list for the first available incidence. -/
def incident (x : NextInput) (i : ℕ) : Bool :=
  decide (0 < x.2.1.getD i 0) &&
    (decide ((record x.1 i).1.1 = x.2.2) || decide ((record x.1 i).1.2 = x.2.2))

def nextIndex (x : NextInput) : Option ℕ :=
  (List.range x.1.2.length).find? (incident x)

def arrival (x : NextInput) (i : ℕ) : Arc :=
  let ab := (record x.1 i).1
  (i, if ab.1 = x.2.2 then ab.2 else ab.1)

def next (x : NextInput) : Option Arc :=
  (nextIndex x).map (arrival x)

theorem incident_time :
    ComputableInPolyTime (fun z : NextInput × ℕ => incident z.1 z.2)
      (encProd nextInputEnc encUnary) encBool := by
  have p := fst nextInputEnc encUnary
  have i := snd nextInputEnc encUnary
  have e := (record_time.comp (p.fst'.prod i)).fst'
  have n := listGetDWithInput p.snd'.fst' i 0
  exact bool_and.comp ((unary_lt.comp ((const 0).prod n)).prod
    (bool_or.comp ((e.fst'.decide_eq' p.snd'.snd').prod (e.snd'.decide_eq' p.snd'.snd'))))

theorem nextIndex_time : ComputableInPolyTime nextIndex nextInputEnc (encOption encUnary) :=
  findWithInput (test := incident)
    (range.comp ((length_list edgeEnc).comp (id' (encIn := nextInputEnc)).fst'.snd'))
    incident_time

theorem arrival_time :
    ComputableInPolyTime (fun z : NextInput × ℕ => arrival z.1 z.2)
      (encProd nextInputEnc encUnary) arcEnc := by
  have p := fst nextInputEnc encUnary
  have i := snd nextInputEnc encUnary
  have e := (record_time.comp (p.fst'.prod i)).fst'
  exact (i.prod ((e.fst'.decide_eq' p.snd'.snd').ite e.snd' e.fst')).of_enc_eq fun _ => by
    simp [arrival,Function.comp_apply]

theorem next_time : ComputableInPolyTime next nextInputEnc (encOption arcEnc) := by
  have i := optionGetDWithInput nextIndex_time (const 0)
  have a := arrival_time.comp ((id' (encIn := nextInputEnc)).prod i)
  apply ((optionIsSome nextIndex_time).ite ((optionSome arcEnc).comp a) (const none)).of_enc_eq
  intro z
  cases h : nextIndex z <;> simp [next,Function.comp_apply,h]

def used (p : Route) (e : ℕ) : ℕ :=
  (p.filter (fun a => decide (a.1 = e))).length

def residual (n : List ℕ) (p : Route) : List ℕ :=
  (List.range n.length).map fun i => n.getD i 0 - used p i

theorem used_time : ComputableInPolyTime (fun z : Route × ℕ => used z.1 z.2)
    (encProd routeEnc encUnary) encUnary := by
  have p := fst (encProd routeEnc encUnary) arcEnc
  have a := snd (encProd routeEnc encUnary) arcEnc
  apply ((length_list arcEnc).comp (filterWithInput
    (test := fun z a => decide (a.1 = z.2)) (fst routeEnc encUnary)
    (a.fst'.decide_eq' p.snd'))).of_enc_eq
  intro z
  rfl

theorem residual_time : ComputableInPolyTime (fun z : List ℕ × Route => residual z.1 z.2)
    (encProd multiplicityEnc routeEnc) multiplicityEnc := by
  have p := fst (encProd multiplicityEnc routeEnc) encUnary
  have i := snd (encProd multiplicityEnc routeEnc) encUnary
  exact listTabulate (g := fun z i => z.1.getD i 0 - used z.2 i)
    ((length_list encUnary).comp (fst multiplicityEnc routeEnc))
    (unary_sub' (listGetDWithInput p.fst' i 0) ((used_time.comp (p.snd'.prod i)).of_enc_eq fun _ => rfl))

/-- The state holds the current vertex and the edges already traversed.
Residual multiplicities are computed from the fixed initial list. -/
abbrev TrailStatic := Net × List ℕ
abbrev trailStaticEnc := encProd netEnc multiplicityEnc
abbrev State := ℕ × Route
abbrev stateEnc := encProd encUnary routeEnc
abbrev TrailInput := TrailStatic × (ℕ × ℕ)
abbrev trailInputEnc := encProd trailStaticEnc (encProd encUnary encUnary)

def trailStep (g : TrailStatic) (s : State) : State :=
  match next (g.1,(residual g.2 s.2,s.1)) with
  | none => s
  | some a => (a.2,s.2 ++ [a])

def trail (x : TrailInput) : Route :=
  (((trailStep x.1)^[x.2.2]) (x.2.1,[])).2

theorem trailStep_time : ComputableInPolyTime
    (fun z : TrailStatic × State => trailStep z.1 z.2)
    (encProd trailStaticEnc stateEnc) stateEnc := by
  have p := fst trailStaticEnc stateEnc
  have s := snd trailStaticEnc stateEnc
  have n := residual_time.comp (p.snd'.prod s.snd')
  have q := next_time.comp (p.fst'.prod (n.prod s.fst'))
  have a := optionGetDWithInput q (const (0,0))
  have one := (cons arcEnc).comp (a.prod (const []))
  have out := a.snd'.prod ((listAppend arcEnc).comp (s.snd'.prod one))
  apply ((optionIsSome q).ite out s).of_enc_eq
  intro z
  cases h : next (z.1.1,(residual z.1.2 z.2.2,z.2.1)) <;> simp [trailStep,Function.comp_apply,h]

/-- Every next arc has encoding length linear in the static graph size. -/
theorem next_size {x : NextInput} {a : Arc} (h : next x = some a) :
    (arcEnc a).length ≤ 3*(netEnc x.1).length+1 := by
  unfold next at h
  cases hi : nextIndex x with
  | none => simp [hi] at h
  | some i =>
    have hm : i < x.1.2.length := by simpa [nextIndex] using List.mem_of_find?_eq_some hi
    have h' : arrival x i = a := by simpa [hi] using h
    subst a
    have hsize : (edgeEnc (record x.1 i)).length ≤ (netEnc x.1).length := by
      have hh : record x.1 i ∈ x.1.2 := by
        simpa [record,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hm] using List.getElem_mem (l := x.1.2) hm
      have hp : 2*(edgeEnc (record x.1 i)).length+1 ∈
          x.1.2.map (fun e => 2*(edgeEnc e).length+1) := List.mem_map.mpr ⟨_,hh,rfl⟩
      have hs := List.le_sum_of_mem hp
      have hN : (netEnc x.1).length = 2*(encUnary x.1.1).length+1+
          (x.1.2.map (fun e => 2*(edgeEnc e).length+1)).sum := by
        exact (length_encProd encUnary (encList edgeEnc) x.1).trans
          (congrArg (fun q => 2*(encUnary x.1.1).length+1+q) (length_encList edgeEnc x.1.2))
      rw [hN]
      omega
    have hlen : x.1.2.length ≤ (netEnc x.1).length := by
      have hh := List.sum_le_sum (l := x.1.2) (f := fun _ => 1)
        (g := fun e => 2*(edgeEnc e).length+1) (by intro; omega)
      have hsum : (x.1.2.map (fun _ => 1)).sum = x.1.2.length := by
        induction x.1.2 with
        | nil => rfl
        | cons a l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
      have hh' : x.1.2.length ≤ (x.1.2.map (fun e => 2*(edgeEnc e).length+1)).sum := hsum ▸ hh
      have hN : (netEnc x.1).length = 2*(encUnary x.1.1).length+1+
          (x.1.2.map (fun e => 2*(edgeEnc e).length+1)).sum := by
        exact (length_encProd encUnary (encList edgeEnc) x.1).trans
          (congrArg (fun q => 2*(encUnary x.1.1).length+1+q) (length_encList edgeEnc x.1.2))
      rw [hN]
      omega
    have hw : (record x.1 i).1.1 ≤ (netEnc x.1).length ∧
        (record x.1 i).1.2 ≤ (netEnc x.1).length := by
      have ht : (record x.1 i).1.1 ≤ (edgeEnc (record x.1 i)).length ∧
          (record x.1 i).1.2 ≤ (edgeEnc (record x.1 i)).length := by
        simp only [edgeEnc,length_encProd,encUnary_apply,List.length_replicate]
        omega
      exact ⟨ht.1.trans hsize,ht.2.trans hsize⟩
    have hA : (arcEnc (arrival x i)).length = 2*i+1+
        (if (record x.1 i).1.1 = x.2.2 then (record x.1 i).1.2 else (record x.1 i).1.1) := by
      exact (length_encProd encUnary encUnary (arrival x i)).trans (by
        simp only [arrival,encUnary_apply,List.length_replicate])
    rw [hA]
    split <;> omega

theorem trailStep_growth (g : TrailStatic) (s : State) :
    (stateEnc (trailStep g s)).length ≤ (stateEnc s).length+ (12*(netEnc g.1).length+8) := by
  unfold trailStep
  split
  · omega
  next a h =>
    have hh := next_size h
    change (arcEnc a).length ≤ 3*(netEnc g.1).length+1 at hh
    have hA : (arcEnc a).length = 2*a.1+1+a.2 := by
      exact (length_encProd encUnary encUnary a).trans (by simp [encUnary_apply])
    have ha : 2*a.1+1+a.2 ≤ 3*(netEnc g.1).length+1 := hA ▸ hh
    rw [show (stateEnc (a.2,s.2 ++ [a])).length =
        2*a.2+1+(routeEnc s.2).length+(2*(arcEnc a).length+1) by
      change (encProd encUnary (encList arcEnc) (a.2,s.2 ++ [a])).length = _
      rw [length_encProd,length_encList]
      simp only [encUnary_apply,List.length_replicate,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
      rw [length_encList]
      omega]
    have hs : (stateEnc s).length = 2*s.1+1+(routeEnc s.2).length := by
      change (encProd encUnary routeEnc s).length = _
      simp [length_encProd,encUnary_apply]
    rw [hs,hA]
    omega

theorem graphSize_time : ComputableInPolyTime (fun g : Net => (netEnc g).length) netEnc encUnary :=
  (length encBool).comp (show ComputableInPolyTime (fun g : Net => netEnc g) netEnc encBits from .of_eq fun _ => rfl)

theorem trail_time : ComputableInPolyTime trail trailInputEnc routeEnc := by
  have p := fst trailStaticEnc (encProd encUnary encUnary)
  have f := snd trailStaticEnc (encProd encUnary encUnary)
  have b := unary_add' (unary_mul' (const 12) (graphSize_time.comp p.fst')) (const 8)
  exact (iterateWith_of_bounded_growth (step := trailStep) p f.snd'
    (f.fst'.prod (const [])) trailStep_time b.polyBounded
    (fun z s => trailStep_growth z.1 s)).snd'

#print axioms trail_time

theorem routeEnc_append (p q : Route) :
    (routeEnc (p ++ q)).length = (routeEnc p).length + (routeEnc q).length := by
  simp only [routeEnc,length_encList,List.map_append,List.sum_append]

theorem routeEnc_singleton (a : Arc) :
    (routeEnc [a]).length = 2*(arcEnc a).length+1 := by
  simp only [routeEnc,length_encList,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero]

theorem trailStep_route_growth (g : TrailStatic) (s : State) :
    (routeEnc (trailStep g s).2).length ≤ (routeEnc s.2).length+(6*(netEnc g.1).length+3) := by
  unfold trailStep
  split
  · omega
  next a h =>
    have hh := next_size h
    change (arcEnc a).length ≤ 3*(netEnc g.1).length+1 at hh
    change (routeEnc (s.2 ++ [a])).length ≤ _
    rw [routeEnc_append,routeEnc_singleton]
    omega

theorem trail_size (x : TrailInput) :
    (routeEnc (trail x)).length ≤ x.2.2*(6*(netEnc x.1.1).length+3) := by
  unfold trail
  generalize x.2.2 = f
  induction f with
  | zero => simp [routeEnc]
  | succ f ih =>
    rw [Function.iterate_succ_apply']
    have hh := trailStep_route_growth x.1 ((trailStep x.1)^[f] (x.2.1,[]))
    rw [Nat.succ_mul]
    omega

/-- All vertex occurrences on a route, including both endpoints. -/
def vertexAt (r : ℕ) (p : Route) (j : ℕ) : ℕ :=
  if j = 0 then r else (p.getD (j-1) (0,0)).2

theorem vertexAt_time {γ : Type} {src : γ ↪ List Bool} {r : γ → ℕ} {p : γ → Route} {j : γ → ℕ}
    (hr : ComputableInPolyTime r src encUnary) (hp : ComputableInPolyTime p src routeEnc)
    (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun z => vertexAt (r z) (p z) (j z)) src encUnary := by
  exact ((hj.decide_eq' (const 0)).ite hr (listGetDWithInput hp (unary_sub' hj (const 1)) (0,0)).snd').of_enc_eq
    fun _ => by simp [vertexAt,Function.comp_apply]

/-- Search route occurrences in their own order, not the vertex set. -/
def pickIndex (x : TrailInput) (p : Route) : Option ℕ :=
  (List.range (p.length+1)).find? fun j =>
    (next (x.1.1,(residual x.1.2 p,vertexAt x.2.1 p j))).isSome

theorem pickIndex_time : ComputableInPolyTime
    (fun z : TrailInput × Route => pickIndex z.1 z.2)
    (encProd trailInputEnc routeEnc) (encOption encUnary) := by
  have x := fst (encProd trailInputEnc routeEnc) encUnary
  have j := snd (encProd trailInputEnc routeEnc) encUnary
  have r := vertexAt_time x.fst'.snd'.fst' x.snd' j
  have n := residual_time.comp (x.fst'.fst'.snd'.prod x.snd')
  have e := next_time.comp (x.fst'.fst'.fst'.prod (n.prod r))
  have test : ComputableInPolyTime (fun z : (TrailInput × Route) × ℕ =>
    (next (z.1.1.1.1,(residual z.1.1.1.2 z.1.2,vertexAt z.1.1.2.1 z.1.2 z.2))).isSome)
    (encProd (encProd trailInputEnc routeEnc) encUnary) encBool := (optionIsSome e).of_enc_eq fun _ => rfl
  have l := range.comp (unary_add' ((length_list arcEnc).comp (snd trailInputEnc routeEnc)) (const 1))
  exact findWithInput (test := fun z j => (next (z.1.1.1,
      (residual z.1.1.2 z.2,vertexAt z.1.2.1 z.2 j))).isSome) l test

/-- Slicing with unary indices is computable by tabulation. -/
theorem take_time : ComputableInPolyTime (fun z : Route × ℕ => z.1.take z.2)
    (encProd routeEnc encUnary) routeEnc := by
  have p := fst routeEnc encUnary
  have j := snd routeEnc encUnary
  have len := (length_list arcEnc).comp p
  have n : ComputableInPolyTime (fun z : Route × ℕ => min z.2 z.1.length)
      (encProd routeEnc encUnary) encUnary :=
    ((unary_le.comp (j.prod len)).ite j len).of_enc_eq fun _ => by simp [Nat.min_def]
  have q := fst (encProd routeEnc encUnary) encUnary
  have i := snd (encProd routeEnc encUnary) encUnary
  apply (listTabulate (g := fun z i => z.1.getD i (0,0)) n
    (listGetDWithInput q.fst' i (0,0))).of_enc_eq
  intro z
  congr 1
  apply List.ext_getElem
  · simp [Function.comp_apply,Nat.min_def]
  · intro l hl hr
    simp only [List.getElem_map,List.getElem_range]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by
      simp only [List.length_map,List.length_range] at hr
      exact lt_of_lt_of_le hr (min_le_right _ _))]
    simp

theorem drop_time : ComputableInPolyTime (fun z : Route × ℕ => z.1.drop z.2)
    (encProd routeEnc encUnary) routeEnc := by
  have p := fst routeEnc encUnary
  have j := snd routeEnc encUnary
  have len := (length_list arcEnc).comp p
  have n := unary_sub' len j
  have q := fst (encProd routeEnc encUnary) encUnary
  have i := snd (encProd routeEnc encUnary) encUnary
  apply (listTabulate (g := fun z i => z.1.getD (z.2+i) (0,0)) n
    (listGetDWithInput q.fst' (unary_add' q.snd' i) (0,0))).of_enc_eq
  intro z
  congr 1
  apply List.ext_getElem
  · simp [Function.comp_apply]
  · intro l hl hr
    simp only [List.getElem_map,List.getElem_range]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp at hr; omega)]
    simp [Nat.add_comm]

/-- Insertion at the selected occurrence; if the occurrence is the
terminal vertex, this just appends. -/
def spliceAt (p q : Route) (j : ℕ) : Route := p.take j ++ q ++ p.drop j

theorem spliceAt_time : ComputableInPolyTime
    (fun z : (Route × Route) × ℕ => spliceAt z.1.1 z.1.2 z.2)
    (encProd (encProd routeEnc routeEnc) encUnary) routeEnc := by
  have x := id' (encIn := encProd (encProd routeEnc routeEnc) encUnary)
  have p := x.fst'.fst'.prod x.snd'
  have a := (listAppend arcEnc).comp ((take_time.comp p).prod x.fst'.snd')
  exact (listAppend arcEnc).comp (a.prod (drop_time.comp p))

theorem spliceAt_size (p q : Route) (j : ℕ) :
    (routeEnc (spliceAt p q j)).length = (routeEnc p).length+(routeEnc q).length := by
  have hh := routeEnc_append (p.take j) (p.drop j)
  rw [List.take_append_drop] at hh
  simp only [spliceAt,routeEnc_append]
  omega

def completeStep (x : TrailInput) (p : Route) : Route :=
  match pickIndex x p with
  | none => p
  | some j =>
    let q := trail ((x.1.1,residual x.1.2 p),(vertexAt x.2.1 p j,x.2.2))
    spliceAt p q j

theorem completeStep_time : ComputableInPolyTime
    (fun z : TrailInput × Route => completeStep z.1 z.2)
    (encProd trailInputEnc routeEnc) routeEnc := by
  have x := fst trailInputEnc routeEnc
  have p := snd trailInputEnc routeEnc
  have j := optionGetDWithInput pickIndex_time (const 0)
  have n := residual_time.comp (x.fst'.snd'.prod p)
  have r := vertexAt_time x.snd'.fst' p j
  have q := trail_time.comp ((x.fst'.fst'.prod n).prod (r.prod x.snd'.snd'))
  have a := spliceAt_time.comp ((p.prod q).prod j)
  apply ((optionIsSome pickIndex_time).ite a p).of_enc_eq
  intro z
  cases h : pickIndex z.1 z.2 <;> simp [completeStep,Function.comp_apply,h]

theorem completeStep_growth (x : TrailInput) (p : Route) :
    (routeEnc (completeStep x p)).length ≤ (routeEnc p).length+
      x.2.2*(6*(netEnc x.1.1).length+3) := by
  unfold completeStep
  split
  · omega
  next j h =>
    rw [spliceAt_size]
    exact Nat.add_le_add_left (trail_size _) _

def decode (x : TrailInput) : Route := (completeStep x)^[x.2.2] []

/-- A fully machine-checked polynomial running-time theorem for the raw
Euler decoder (including the outer splice loop). Its unary fuel may
be set to at most four times the number of labelled PCTSP edges. -/
theorem decode_time : ComputableInPolyTime decode trailInputEnc routeEnc := by
  have x := id' (encIn := trailInputEnc)
  have f := x.snd'.snd'
  have b := unary_mul' f (unary_add' (unary_mul' (const 6) (graphSize_time.comp x.fst'.fst')) (const 3))
  exact iterateWith_of_bounded_growth (step := completeStep) x f (const []) completeStep_time b.polyBounded
    (fun x p => completeStep_growth x p)

/-- The PCTSP-specific decoder computes a sufficient fuel from the
number of labelled edges. It needs no external unary fuel input. -/
def decodePCTSP (x : NextInput) : Route :=
  decode ((x.1,x.2.1),(x.2.2,4*x.1.2.length))

theorem decodePCTSP_time : ComputableInPolyTime decodePCTSP nextInputEnc routeEnc := by
  have x := id' (encIn := nextInputEnc)
  have f := unary_mul' (const 4) ((length_list edgeEnc).comp x.fst'.snd')
  exact decode_time.comp ((x.fst'.prod x.snd'.fst').prod (x.snd'.snd'.prod f))

#print axioms decode_time
#print axioms decodePCTSP_time
end PCTSP.RuntimeEuler
