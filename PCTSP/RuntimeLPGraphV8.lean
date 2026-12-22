module

public import PCTSP.RuntimeLPCompileV8
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

@[expose] public section

namespace PCTSP.CompactLPSolverV8.GraphTape
open Finset Model CompactRootFlowV7
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Vertex := ℕ × ℚ
abbrev Edge := ℕ × (Vertex × (Vertex × ℚ))
abbrev Input := ℕ × (Vertex × (List Vertex × List Edge))

abbrev vertexEnc := encProd encNat encRat
abbrev edgeEnc := encProd encNat (encProd vertexEnc (encProd vertexEnc encRat))
abbrev inputEnc := encProd encUnary (encProd vertexEnc (encProd (encList vertexEnc) (encList edgeEnc)))

def rawGraph : Graph Vertex Edge := ⟨fun e => e.2.1,fun e => e.2.2.1⟩
def rawCost (e : Edge) : ℚ := e.2.2.2
def rawPenalty (v : Vertex) : ℚ := v.2

abbrev X := Var Vertex Edge
abbrev R := Row Vertex Edge
abbrev AX := RootVar Vertex Edge
abbrev AR := RootRow Vertex Edge

abbrev boolPairEnc := encProd encBool encBool
abbrev vArcEnc := encProd vertexEnc (encProd edgeEnc encBool)
abbrev xEnc := encSum edgeEnc (encSum vertexEnc vArcEnc)
abbrev vArcRowEnc := encProd vertexEnc (encProd edgeEnc boolPairEnc)
abbrev balanceRowEnc := encProd vertexEnc (encProd vertexEnc encBool)
abbrev rEnc := encSum edgeEnc (encSum (encProd vertexEnc encBool)
  (encSum encBool (encSum vArcRowEnc balanceRowEnc)))
abbrev axEnc := encSum xEnc (encSum rEnc rEnc)
abbrev arEnc := encSum rEnc (encSum xEnc encUnit)

def both {A B : Type} (a : List A) (b : List B) : List (A ⊕ B) :=
  a.map Sum.inl ++ b.map Sum.inr

def pairs {A B : Type} (a : List A) (b : List B) : List (A × B) :=
  a.flatMap fun x => b.map (Prod.mk x)

def vars (z : Input) : List X :=
  let vs := z.2.2.1
  let es := z.2.2.2
  both es (both vs (pairs vs (pairs es [false,true])))

def rows (z : Input) : List R :=
  let vs := z.2.2.1
  let es := z.2.2.2
  both es (both (pairs vs [false,true])
    (both [false,true] (both (pairs vs (pairs es (pairs [false,true] [false,true])))
      (pairs vs (pairs vs [false,true])))))

def affineVars (z : Input) : List AX := both (vars z) (both (rows z) (rows z))
def affineRows (z : Input) : List AR := both (rows z) (both (vars z) [()])

def table (z : Input) : List (List ℚ) :=
  (affineRows z).map fun i => rootB rawCost rawPenalty i ::
    (affineVars z).map fun j => rootA rawGraph z.2.1 rawCost rawPenalty i j

def compileTable (z : Input) : AffineTape :=
  (z.1,(affineVars z).length,table z)

theorem both_time {A B : Type} (a : A ↪ List Bool) (b : B ↪ List Bool) :
    ComputableInPolyTime (fun p : List A × List B => both p.1 p.2)
      (encProd (encList a) (encList b)) (encList (encSum a b)) := by
  unfold both
  exact (listAppend _).comp
    ((mapWithInput (fst _ _) ((sumInl a b).comp (snd _ _))).prod
     (mapWithInput (snd _ _) ((sumInr a b).comp (snd _ _))))

theorem pairs_time {A B : Type} (a : A ↪ List Bool) (b : B ↪ List Bool) :
    ComputableInPolyTime (fun p : List A × List B => pairs p.1 p.2)
      (encProd (encList a) (encList b)) (encList (encProd a b)) := by
  unfold pairs
  exact flatMapWithInput (fst _ _)
    (mapWithInput ((snd _ _).comp (fst _ _))
      (((snd _ _).comp (fst _ _)).prod (snd _ _)))

private theorem both_list_time {G A B : Type} {g : G ↪ List Bool}
    {a : A ↪ List Bool} {b : B ↪ List Bool} {f : G → List A} {h : G → List B}
    (hf : ComputableInPolyTime f g (encList a))
    (hh : ComputableInPolyTime h g (encList b)) :
    ComputableInPolyTime (fun z => both (f z) (h z)) g (encList (encSum a b)) :=
  (both_time a b).comp (hf.prod hh)

private theorem pairs_list_time {G A B : Type} {g : G ↪ List Bool}
    {a : A ↪ List Bool} {b : B ↪ List Bool} {f : G → List A} {h : G → List B}
    (hf : ComputableInPolyTime f g (encList a))
    (hh : ComputableInPolyTime h g (encList b)) :
    ComputableInPolyTime (fun z => pairs (f z) (h z)) g (encList (encProd a b)) :=
  (pairs_time a b).comp (hf.prod hh)

theorem vars_time : ComputableInPolyTime vars inputEnc (encList xEnc) := by
  unfold vars
  let p := id' (encIn := inputEnc)
  exact both_list_time p.snd'.snd'.snd'
    (both_list_time p.snd'.snd'.fst'
      (pairs_list_time p.snd'.snd'.fst'
        (pairs_list_time p.snd'.snd'.snd' (const [false,true]))))

theorem rows_time : ComputableInPolyTime rows inputEnc (encList rEnc) := by
  unfold rows
  let p := id' (encIn := inputEnc)
  let vs := p.snd'.snd'.fst'
  let es := p.snd'.snd'.snd'
  exact both_list_time es (both_list_time (pairs_list_time vs (const [false,true]))
    (both_list_time (const [false,true]) (both_list_time
      (pairs_list_time vs (pairs_list_time es (pairs_list_time (const [false,true]) (const [false,true]))))
      (pairs_list_time vs (pairs_list_time vs (const [false,true]))))))

theorem affineVars_time :
    ComputableInPolyTime affineVars inputEnc (encList axEnc) :=
  both_list_time vars_time (both_list_time rows_time rows_time)

theorem affineRows_time :
    ComputableInPolyTime affineRows inputEnc (encList arEnc) :=
  both_list_time rows_time (both_list_time vars_time (const [()]))

local instance xDec : DecidableEq X := by
  letI : DecidableEq Vertex := inferInstance
  letI : DecidableEq Edge := inferInstance
  unfold X Var
  infer_instance

def dlt (a : ℚ) (j k : X) : ℚ := if k = j then a else 0
def inc (v : Vertex) (e : Edge) : ℚ :=
  (if e.2.2.1 = v then 1 else 0) - (if e.2.1 = v then 1 else 0)
def req (r t v : Vertex) : ℚ :=
  (if v = t then 2 else 0) - (if v = r then 2 else 0)

def balanceEntry (r t v : Vertex) (j : X) : ℚ :=
  j.elim (fun _ => 0) (Sum.elim
    (fun u => if u = t then -req r t v else 0)
    (fun z => if z.1 = t then if z.2.2 then -inc v z.2.1 else inc v z.2.1 else 0))

def baseEntry (r : Vertex) (i : R) (j : X) : ℚ :=
  i.elim (fun e => dlt 1 (.inl e) j)
    (Sum.elim (fun z => dlt (if z.2 then -1 else 1) (.inr (.inl z.1)) j)
      (Sum.elim (fun b => dlt (if b then -1 else 1) (.inr (.inl r)) j)
        (Sum.elim
          (fun z => if z.2.2.2 then dlt 1 (.inl z.2.1) j +
              dlt (-1) (.inr (.inr (z.1,z.2.1,z.2.2.1))) j
            else dlt 1 (.inr (.inr (z.1,z.2.1,z.2.2.1))) j)
          (fun z => if z.2.2 then -balanceEntry r z.1 z.2.1 j
            else balanceEntry r z.1 z.2.1 j))))

def baseConst (i : R) : ℚ :=
  i.elim (fun _ => 0)
    (Sum.elim (fun z => if z.2 then 1 else 0)
      (Sum.elim (fun b => if b then 1 else -1)
        (fun _ => 0)))

def baseObj (j : X) : ℚ := j.elim rawCost (Sum.elim (fun v => -rawPenalty v) (fun _ => 0))

theorem baseEntry_eq (r : Vertex) (i : R) (j : X) :
    baseEntry r i j = lpA rawGraph r i j := by
  rcases i with e|⟨v,b⟩|b|⟨t,e,b,b'⟩|⟨t,v,b⟩
  · rfl
  · cases b <;> rfl
  · cases b <;> rfl
  · cases b' <;> rfl
  · cases b <;> rcases j with e|u|⟨u,e,d⟩ <;> rfl

theorem baseConst_eq (i : R) : baseConst i = (lpB : R → ℚ) i := by
  rcases i with e|⟨v,b⟩|b|⟨t,e,b,b'⟩|⟨t,v,b⟩
  · rfl
  · cases b <;> rfl
  · cases b <;> rfl
  · cases b' <;> rfl
  · cases b <;> rfl

theorem baseObj_eq (j : X) : baseObj j = obj rawCost rawPenalty j := by
  rcases j with e|v|⟨t,e,b⟩ <;> rfl

def affEntry (r : Vertex) (i : AR) (j : AX) : ℚ :=
  i.elim (fun i => j.elim (baseEntry r i)
    (Sum.elim (fun _ => 0) (fun h => if h = i then -1 else 0)))
    (Sum.elim (fun i => j.elim (fun _ => 0)
      (Sum.elim (fun h => baseEntry r h i) (fun _ => 0)))
      (fun _ => j.elim baseObj (Sum.elim baseConst (fun _ => 0))))

def affConst (i : AR) : ℚ := i.elim (fun i => -baseConst i)
  (Sum.elim baseObj (fun _ => 0))

theorem affEntry_eq (r : Vertex) (i : AR) (j : AX) :
    affEntry r i j = rootA rawGraph r rawCost rawPenalty i j := by
  rcases i with i|i|u <;> rcases j with j|j|j <;>
    simp [affEntry,rootA,affineA,pack,baseEntry_eq,baseConst_eq,baseObj_eq]

theorem affConst_eq (i : AR) : affConst i = rootB rawCost rawPenalty i := by
  rcases i with i|i|u <;> simp [affConst,rootB,affineB,baseConst_eq,baseObj_eq]

private theorem ifEq {G A B : Type} [DecidableEq A] {g : G ↪ List Bool}
    {a : A ↪ List Bool} {b : B ↪ List Bool}
    {f h : G → A} {l r : G → B}
    (hf : ComputableInPolyTime f g a) (hh : ComputableInPolyTime h g a)
    (hl : ComputableInPolyTime l g b) (hr : ComputableInPolyTime r g b) :
    ComputableInPolyTime (fun z => if f z = h z then l z else r z) g b := by
  simpa only [decide_eq_true_eq] using (hf.decide_eq' hh).ite hl hr

theorem dlt_time : ComputableInPolyTime (fun p : ℚ × X × X => dlt p.1 p.2.1 p.2.2)
    (encProd encRat (encProd xEnc xEnc)) encRat := by
  unfold dlt
  exact ifEq (snd _ _).snd' (snd _ _).fst' (fst _ _) (const 0)

theorem inc_time : ComputableInPolyTime (fun p : Vertex × Edge => inc p.1 p.2)
    (encProd vertexEnc edgeEnc) encRat := by
  unfold inc
  exact rat_sub' (ifEq (snd _ _).snd'.snd'.fst' (fst _ _) (const 1) (const 0))
    (ifEq (snd _ _).snd'.fst' (fst _ _) (const 1) (const 0))

theorem req_time : ComputableInPolyTime (fun p : Vertex × Vertex × Vertex => req p.1 p.2.1 p.2.2)
    (encProd vertexEnc (encProd vertexEnc vertexEnc)) encRat := by
  unfold req
  exact rat_sub' (ifEq (snd _ _).snd' (snd _ _).fst' (const 2) (const 0))
    (ifEq (snd _ _).snd' (fst _ _) (const 2) (const 0))

set_option maxHeartbeats 500000 in
theorem balanceEntry_time :
    ComputableInPolyTime (fun p : (Vertex × Vertex × Vertex) × X =>
      balanceEntry p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd vertexEnc (encProd vertexEnc vertexEnc)) xEnc) encRat := by
  unfold balanceEntry
  refine sumElimWithInput (snd _ _) (const 0) (sumElimWithInput (snd _ _) ?_ ?_)
  · let gEnc := encProd (encProd vertexEnc (encProd vertexEnc vertexEnc)) xEnc
    let hEnc := encProd gEnc (encSum vertexEnc vArcEnc)
    let p := (fst hEnc vertexEnc).fst'.fst'
    exact ifEq (snd hEnc vertexEnc) p.snd'.fst' (rat_neg.comp (req_time.comp p)) (const 0)
  · let gEnc := encProd (encProd vertexEnc (encProd vertexEnc vertexEnc)) xEnc
    let hEnc := encProd gEnc (encSum vertexEnc vArcEnc)
    let p := (fst hEnc vArcEnc).fst'.fst'
    let z := snd hEnc vArcEnc
    have hi := inc_time.comp (p.snd'.snd'.prod z.snd'.fst')
    exact ifEq z.fst' p.snd'.fst' (z.snd'.snd'.ite (rat_neg.comp hi) hi) (const 0)

set_option maxHeartbeats 1500000 in
theorem baseEntry_time :
    ComputableInPolyTime (fun p : (Vertex × R) × X => baseEntry p.1.1 p.1.2 p.2)
      (encProd (encProd vertexEnc rEnc) xEnc) encRat := by
  unfold baseEntry
  let gEnc := encProd (encProd vertexEnc rEnc) xEnc
  let r0 := encProd vertexEnc encBool
  let r1 := encSum encBool (encSum vArcRowEnc balanceRowEnc)
  let r2 := encSum vArcRowEnc balanceRowEnc
  let h1 := encProd gEnc (encSum r0 r1)
  let h2 := encProd h1 r1
  let h3 := encProd h2 r2
  let xedge := sumInl edgeEnc (encSum vertexEnc vArcEnc)
  let xvertex := (sumInr edgeEnc (encSum vertexEnc vArcEnc)).comp (sumInl vertexEnc vArcEnc)
  let xarc := (sumInr edgeEnc (encSum vertexEnc vArcEnc)).comp (sumInr vertexEnc vArcEnc)
  refine sumElimWithInput (fst _ _).snd' ?_ (sumElimWithInput (snd _ _) ?_
    (sumElimWithInput (snd _ _) ?_ (sumElimWithInput (snd _ _) ?_ ?_)))
  · let p := fst gEnc edgeEnc
    exact dlt_time.comp ((const 1).prod ((xedge.comp (snd gEnc edgeEnc)).prod p.snd'))
  · let p := (fst h1 r0).fst'
    let z := snd h1 r0
    exact dlt_time.comp ((z.snd'.ite (const (-1)) (const 1)).prod
      ((xvertex.comp z.fst').prod p.snd'))
  · let p := (fst h2 encBool).fst'.fst'
    let z := snd h2 encBool
    exact dlt_time.comp ((z.ite (const (-1)) (const 1)).prod
      ((xvertex.comp p.fst'.fst').prod p.snd'))
  · let p := (fst h3 vArcRowEnc).fst'.fst'.fst'
    let z := snd h3 vArcRowEnc
    have xi := xedge.comp z.snd'.fst'
    have fi := xarc.comp (z.fst'.prod (z.snd'.fst'.prod z.snd'.snd'.fst'))
    have e1 := dlt_time.comp ((const 1).prod (xi.prod p.snd'))
    have f1 := dlt_time.comp ((const 1).prod (fi.prod p.snd'))
    have fm := dlt_time.comp ((const (-1)).prod (fi.prod p.snd'))
    exact z.snd'.snd'.snd'.ite (rat_add' e1 fm) f1
  · let p := (fst h3 balanceRowEnc).fst'.fst'.fst'
    let z := snd h3 balanceRowEnc
    have b := balanceEntry_time.comp
      ((p.fst'.fst'.prod (z.fst'.prod z.snd'.fst')).prod p.snd')
    exact z.snd'.snd'.ite (rat_neg.comp b) b

theorem baseConst_time : ComputableInPolyTime baseConst rEnc encRat := by
  unfold baseConst
  refine sumElimWithInput id' (const 0) (sumElimWithInput (snd _ _) ?_
    (sumElimWithInput (snd _ _) ?_ (const 0)))
  · exact (snd _ _).snd'.ite (const 1) (const 0)
  · exact (snd _ _).ite (const 1) (const (-1))

theorem baseObj_time : ComputableInPolyTime baseObj xEnc encRat := by
  unfold baseObj
  exact sumElim (id' (encIn := edgeEnc)).snd'.snd'.snd'
    (sumElim (rat_neg.comp (snd _ _)) (const 0))

set_option maxHeartbeats 1500000 in
theorem affEntry_time : ComputableInPolyTime
    (fun p : (Vertex × AR) × AX => affEntry p.1.1 p.1.2 p.2)
      (encProd (encProd vertexEnc arEnc) axEnc) encRat := by
  unfold affEntry
  let gEnc := encProd (encProd vertexEnc arEnc) axEnc
  let rr := encSum rEnc rEnc
  let g0 := encProd gEnc rEnc
  let g00 := encProd g0 rr
  let g1 := encProd gEnc (encSum xEnc encUnit)
  let g10 := encProd g1 xEnc
  let g100 := encProd g10 rr
  let g11 := encProd g1 encUnit
  let g110 := encProd g11 rr
  refine sumElimWithInput (fst _ _).snd' ?_ (sumElimWithInput (snd _ _) ?_ ?_)
  · refine sumElimWithInput (fst _ _).snd' ?_
      (sumElimWithInput (snd _ _) (const 0) ?_)
    · let f := fst g0 xEnc
      exact baseEntry_time.comp ((f.fst'.fst'.fst'.prod f.snd').prod (snd g0 xEnc))
    · exact ifEq (snd g00 rEnc) (fst g00 rEnc).fst'.snd' (const (-1)) (const 0)
  · refine sumElimWithInput (fst _ _).fst'.snd' (const 0)
      (sumElimWithInput (snd _ _) ?_ (const 0))
    let f := fst g100 rEnc
    exact baseEntry_time.comp
      ((f.fst'.fst'.fst'.fst'.fst'.prod (snd g100 rEnc)).prod f.fst'.snd')
  · refine sumElimWithInput (fst _ _).fst'.snd' ?_
      (sumElimWithInput (snd _ _) ?_ (const 0))
    · exact baseObj_time.comp (snd g11 xEnc)
    · exact baseConst_time.comp (snd g110 rEnc)

theorem affConst_time : ComputableInPolyTime affConst arEnc encRat := by
  unfold affConst
  exact sumElim (rat_neg.comp baseConst_time) (sumElim baseObj_time (const 0))

theorem table_time : ComputableInPolyTime table inputEnc (encList (encList encRat)) := by
  unfold table
  simp only [← affConst_eq, ← affEntry_eq]
  refine mapWithInput affineRows_time ?_
  refine cons' (affConst_time.comp (snd _ _)) ?_
  exact mapWithInput (affineVars_time.comp (fst _ _))
    (affEntry_time.comp (((fst _ _).fst'.snd'.fst'.prod (fst _ _).snd').prod (snd _ _)))

theorem compileTable_time : ComputableInPolyTime compileTable inputEnc affineTapeEnc := by
  unfold compileTable
  exact (fst _ _).prod ((length_list' affineVars_time).prod table_time)

def solveGraph (z : Input) : Bool × List ℚ := solveAffineTape (compileTable z)

theorem solveGraph_time : ComputableInPolyTime solveGraph inputEnc (encProd encBool (encList encRat)) :=
  solveAffineTape_time.comp compileTable_time

theorem both_length {A B : Type} (a : List A) (b : List B) :
    (both a b).length = a.length + b.length := by
  simp [both]

theorem pairs_length {A B : Type} (a : List A) (b : List B) :
    (pairs a b).length = a.length * b.length := by
  induction a with
  | nil => simp [pairs]
  | cons x a ih =>
    change (b.map (Prod.mk x) ++ pairs a b).length = (a.length+1) * b.length
    rw [List.length_append, List.length_map, ih]
    ring

/-- Exact sizes, in terms of explicit graph list lengths (also valid on malformed input). -/
theorem graphTape_dimensions (z : Input) :
    let n := z.2.2.1.length
    let m := z.2.2.2.length
    let X := m+n+2*n*m
    let R := m+2*n+2+4*n*m+2*n^2
    (affineVars z).length = X+2*R ∧
    (affineRows z).length = R+X+1 := by
  simp only [affineVars, affineRows, vars, rows, both_length, pairs_length, List.length_cons,
    List.length_nil]
  constructor <;> ring

/-- All rows include the right-hand side followed by every affine variable. -/
theorem compileTable_dimensions (z : Input) :
    (compileTable z).2.2.length = (affineRows z).length ∧
    ∀ row ∈ (compileTable z).2.2, row.length = (compileTable z).2.1+1 := by
  constructor
  · simp [compileTable, table]
  · intro row h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    simp [compileTable, Nat.add_comm]

#print axioms compileTable_time
#print axioms solveGraph_time

end PCTSP.CompactLPSolverV8.GraphTape
