module

public import PCTSP.RuntimeLPGraphV8

@[expose] public section

/-!
Semantic correctness of the explicit graph-tape front end. Vertex and edge
IDs need only be injective; records retain rational data and can represent
labelled parallel edges, including zero-cost edges and loops.
-/
namespace PCTSP.CompactLPSolverV8.GraphTape

open Model CompactRootFlowV7

variable {V E : Type}

def vertexRecord (vid : V → ℕ) (π : V → ℚ) (v : V) : Vertex := (vid v,π v)

def edgeRecord (g : Graph V E) (vid : V → ℕ) (eid : E → ℕ)
    (c : E → ℚ) (π : V → ℚ) (e : E) : Edge :=
  (eid e,(vertexRecord vid π (g.a e),(vertexRecord vid π (g.b e),c e)))

def encodeGraph (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (k : ℕ) (vid : V → ℕ) (eid : E → ℕ) (vs : List V) (es : List E) : Input :=
  (k,(vertexRecord vid π r,(vs.map (vertexRecord vid π),es.map (edgeRecord g vid eid c π))))

private theorem vertexRecord_inj (vid : V → ℕ) (π : V → ℚ) (h : Function.Injective vid) :
    Function.Injective (vertexRecord vid π) :=
  fun _ _ he => h (congrArg Prod.fst he)

private theorem edgeRecord_inj (g : Graph V E) (vid : V → ℕ) (eid : E → ℕ)
    (c : E → ℚ) (π : V → ℚ) (h : Function.Injective eid) :
    Function.Injective (edgeRecord g vid eid c π) :=
  fun _ _ he => h (congrArg Prod.fst he)

def mapVar {V' E' : Type} (fv : V → V') (fe : E → E') : Var V E → Var V' E' :=
  Sum.map fe (Sum.map fv (Prod.map fv (Prod.map fe id)))

def mapRow {V' E' : Type} (fv : V → V') (fe : E → E') : Row V E → Row V' E' :=
  Sum.map fe (Sum.map (Prod.map fv id) (Sum.map id (Sum.map
    (Prod.map fv (Prod.map fe id)) (Prod.map fv (Prod.map fv id)))))

def mapRootVar {V' E' : Type} (fv : V → V') (fe : E → E') : RootVar V E → RootVar V' E' :=
  Sum.map (mapVar fv fe) (Sum.map (mapRow fv fe) (mapRow fv fe))

def mapRootRow {V' E' : Type} (fv : V → V') (fe : E → E') : RootRow V E → RootRow V' E' :=
  Sum.map (mapRow fv fe) (Sum.map (mapVar fv fe) id)

private theorem mapVar_inj {V' E' : Type} {fv : V → V'} {fe : E → E'}
    (hv : Function.Injective fv) (he : Function.Injective fe) :
    Function.Injective (mapVar fv fe) :=
  he.sumMap (hv.sumMap (hv.prodMap (he.prodMap Function.injective_id)))

private theorem mapRow_inj {V' E' : Type} {fv : V → V'} {fe : E → E'}
    (hv : Function.Injective fv) (he : Function.Injective fe) :
    Function.Injective (mapRow fv fe) :=
  he.sumMap ((hv.prodMap Function.injective_id).sumMap (Function.injective_id.sumMap
    ((hv.prodMap (he.prodMap Function.injective_id)).sumMap
      (hv.prodMap (hv.prodMap Function.injective_id)))))

/-- The ordered index lists on the mathematical types, matching the raw front end. -/
def typedVar (vs : List V) (es : List E) : List (Var V E) :=
  both es (both vs (pairs vs (pairs es [false,true])))

def typedRow (vs : List V) (es : List E) : List (Row V E) :=
  both es (both (pairs vs [false,true])
    (both [false,true] (both (pairs vs (pairs es (pairs [false,true] [false,true])))
      (pairs vs (pairs vs [false,true])))))

def typedVars (vs : List V) (es : List E) : List (RootVar V E) :=
  both (typedVar vs es) (both (typedRow vs es) (typedRow vs es))

def typedRows (vs : List V) (es : List E) : List (RootRow V E) :=
  both (typedRow vs es) (both (typedVar vs es) [()])

private theorem both_map {A B A' B' : Type} (a : List A) (b : List B)
    (fa : A → A') (fb : B → B') :
    both (a.map fa) (b.map fb) = (both a b).map (Sum.map fa fb) := by
  simp [both,List.map_map,Function.comp_def]

private theorem pairs_map {A B A' B' : Type} (a : List A) (b : List B)
    (fa : A → A') (fb : B → B') :
    pairs (a.map fa) (b.map fb) = (pairs a b).map (Prod.map fa fb) := by
  simp [pairs,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

private theorem vars_map (vs : List V) (es : List E) (fv : V → Vertex) (fe : E → Edge) :
    vars (0,((0,0),(vs.map fv,es.map fe))) = (typedVar vs es).map (mapVar fv fe) := by
  simp only [vars,typedVar,mapVar]
  change both (es.map fe) (both (vs.map fv) (pairs (vs.map fv) (pairs (es.map fe) [false,true]))) = _
  conv_lhs => rw [show [false,true] = List.map id [false,true] by simp]
  rw [pairs_map,pairs_map,both_map,both_map]

private theorem rows_map (vs : List V) (es : List E) (fv : V → Vertex) (fe : E → Edge) :
    rows (0,((0,0),(vs.map fv,es.map fe))) = (typedRow vs es).map (mapRow fv fe) := by
  simp only [rows,typedRow,mapRow]
  change both (es.map fe) (both (pairs (vs.map fv) [false,true])
    (both [false,true] (both (pairs (vs.map fv) (pairs (es.map fe) (pairs [false,true] [false,true])))
      (pairs (vs.map fv) (pairs (vs.map fv) [false,true]))))) = _
  -- The bool-pair map is definitionally the identity on the four values.
  have hb : [false,true] = List.map id [false,true] := by simp
  conv_lhs => rw [hb]
  simp only [pairs_map,both_map]
  rfl

private theorem affineVars_map (z : Input) (vs : List V) (es : List E)
    (fv : V → Vertex) (fe : E → Edge)
    (hv : z.2.2.1 = vs.map fv) (he : z.2.2.2 = es.map fe) :
    affineVars z = (typedVars vs es).map (mapRootVar fv fe) := by
  have hx : vars z = vars (0,((0,0),(vs.map fv,es.map fe))) := by simp [vars,hv,he]
  have hr : rows z = rows (0,((0,0),(vs.map fv,es.map fe))) := by simp [rows,hv,he]
  simp only [affineVars,typedVars,mapRootVar,hx,hr,vars_map,rows_map,both_map]

private theorem affineRows_map (z : Input) (vs : List V) (es : List E)
    (fv : V → Vertex) (fe : E → Edge)
    (hv : z.2.2.1 = vs.map fv) (he : z.2.2.2 = es.map fe) :
    affineRows z = (typedRows vs es).map (mapRootRow fv fe) := by
  have hx : vars z = vars (0,((0,0),(vs.map fv,es.map fe))) := by simp [vars,hv,he]
  have hr : rows z = rows (0,((0,0),(vs.map fv,es.map fe))) := by simp [rows,hv,he]
  simp only [affineRows,typedRows,mapRootRow,hx,hr,vars_map,rows_map]
  conv_lhs => rw [show [()] = List.map id [()] by simp]
  rw [both_map,both_map]

private theorem both_nodup {A B : Type} {a : List A} {b : List B}
    (ha : a.Nodup) (hb : b.Nodup) : (both a b).Nodup := by
  unfold both
  refine List.Nodup.append (ha.map Sum.inl_injective) (hb.map Sum.inr_injective) ?_
  simp [List.disjoint_left]

private theorem pairs_nodup {A B : Type} {a : List A} {b : List B}
    (ha : a.Nodup) (hb : b.Nodup) : (pairs a b).Nodup := by
  unfold pairs
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => hb.map (fun _ _ h => congrArg Prod.snd h), ?_⟩
  apply ha.imp
  intro x y hxy
  simp only [Function.onFun,List.disjoint_left,List.mem_map]
  rintro _ ⟨u,hu,rfl⟩ ⟨w,hw,h⟩
  exact hxy (congrArg Prod.fst h).symm

private theorem both_all {A B : Type} {a : List A} {b : List B}
    (ha : ∀ i, i ∈ a) (hb : ∀ i, i ∈ b) : ∀ i, i ∈ both a b := by
  intro i
  cases i <;> simp [both,ha,hb]

private theorem pairs_all {A B : Type} {a : List A} {b : List B}
    (ha : ∀ i, i ∈ a) (hb : ∀ i, i ∈ b) : ∀ i, i ∈ pairs a b := by
  rintro ⟨i,j⟩
  simp [pairs,ha,hb]

private theorem bool_nodup : ([false,true] : List Bool).Nodup := by decide
private theorem bool_all : ∀ b : Bool, b ∈ [false,true] := by decide
private theorem unit_nodup : ([()] : List Unit).Nodup := by simp
private theorem unit_all : ∀ b : Unit, b ∈ [()] := by decide

theorem typedVars_nodup (vs : List V) (es : List E) (hv : vs.Nodup) (he : es.Nodup) :
    (typedVars vs es).Nodup := by
  unfold typedVars typedVar typedRow
  repeat' first | apply both_nodup | apply pairs_nodup | exact bool_nodup | exact hv | exact he

theorem typedRows_nodup (vs : List V) (es : List E) (hv : vs.Nodup) (he : es.Nodup) :
    (typedRows vs es).Nodup := by
  unfold typedRows typedVar typedRow
  repeat' first | apply both_nodup | apply pairs_nodup | exact bool_nodup | exact unit_nodup | exact hv | exact he

theorem typedVars_all (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) :
    ∀ j, j ∈ typedVars vs es := by
  unfold typedVars typedVar typedRow
  repeat' first | apply both_all | apply pairs_all | exact bool_all | exact hv | exact he

theorem typedRows_all (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) :
    ∀ i, i ∈ typedRows vs es := by
  unfold typedRows typedVar typedRow
  repeat' first | apply both_all | apply pairs_all | exact bool_all | exact unit_all | exact hv | exact he

variable [DecidableEq V] [DecidableEq E]

/-- The coefficient matrix is natural under injective record maps
preserving both endpoints. -/
private theorem coefficient_record {V' E' : Type} [DecidableEq V'] [DecidableEq E']
    (g : Graph V E) (g' : Graph V' E') (r : V)
    (fv : V → V') (fe : E → E')
    (hv : Function.Injective fv) (he : Function.Injective fe)
    (ha : ∀ e, g'.a (fe e) = fv (g.a e))
    (hb : ∀ e, g'.b (fe e) = fv (g.b e))
    (i : Row V E) (j : Var V E) :
    coefficient g' (fv r) (mapRow fv fe i) (mapVar fv fe j) = coefficient g r i j := by
  have hd (a : ℚ) (p q : Var V E) : delta a (mapVar fv fe p) (mapVar fv fe q) = delta a p q := by
    simp [delta,(mapVar_inj hv he).eq_iff]
  have hinc (v : V) (e : E) : incidence g' (fv v) (fe e) = incidence g v e := by
    simp [incidence,ha,hb,hv.eq_iff]
  have hdem (t v : V) : demand (fv r) (fv t) (fv v) = demand r t v := by
    simp [demand,hv.eq_iff]
  have hbal (t v : V) : balCoeff g' (fv r) (fv t) (fv v) (mapVar fv fe j) = balCoeff g r t v j := by
    rcases j with e | u | ⟨u,e,b⟩ <;> simp [mapVar,balCoeff,hdem,hinc,hv.eq_iff]
  rcases i with e | ⟨v,b⟩ | b | ⟨t,e,b,b'⟩ | ⟨t,v,b⟩
  · exact hd 1 (.inl e) j
  · cases b <;> exact hd _ (.inr (.inl v)) j
  · cases b <;> exact hd _ (.inr (.inl r)) j
  · cases b'
    · exact hd 1 (.inr (.inr (t,e,b))) j
    · change delta 1 (mapVar fv fe (.inl e)) (mapVar fv fe j) +
        delta (-1) (mapVar fv fe (.inr (.inr (t,e,b)))) (mapVar fv fe j) = _
      rw [hd,hd]
      rfl
  · cases b
    · exact hbal t v
    · exact congrArg Neg.neg (hbal t v)

omit [DecidableEq V] [DecidableEq E] in
private theorem constant_record {V' E' : Type} (fv : V → V') (fe : E → E') (i : Row V E) :
    constant (mapRow fv fe i) = constant i := by
  rcases i with e | ⟨v,b⟩ | b | ⟨t,e,b,b'⟩ | ⟨t,v,b⟩
  all_goals try cases b
  all_goals rfl

omit [DecidableEq V] [DecidableEq E] in
private theorem obj_record {V' E' : Type} (fv : V → V') (fe : E → E')
    (c : E → ℚ) (π : V → ℚ) (c' : E' → ℚ) (π' : V' → ℚ)
    (hc : ∀ e, c' (fe e) = c e) (hp : ∀ v, π' (fv v) = π v) (j : Var V E) :
    obj c' π' (mapVar fv fe j) = obj c π j := by
  rcases j with e | v | ⟨t,e,b⟩ <;> simp [obj,mapVar,hc,hp]

private theorem rootA_record {V' E' : Type} [DecidableEq V'] [DecidableEq E']
    (g : Graph V E) (g' : Graph V' E') (r : V)
    (fv : V → V') (fe : E → E')
    (hv : Function.Injective fv) (he : Function.Injective fe)
    (ha : ∀ e, g'.a (fe e) = fv (g.a e))
    (hb : ∀ e, g'.b (fe e) = fv (g.b e))
    (c : E → ℚ) (π : V → ℚ) (c' : E' → ℚ) (π' : V' → ℚ)
    (hc : ∀ e, c' (fe e) = c e) (hp : ∀ v, π' (fv v) = π v)
    (i : RootRow V E) (j : RootVar V E) :
    rootA g' (fv r) c' π' (mapRootRow fv fe i) (mapRootVar fv fe j) = rootA g r c π i j := by
  rcases i with i | i | u <;> rcases j with j | j | j <;>
    simp [rootA,affineA,pack,mapRootRow,mapRootVar,lpA,lpB,
      coefficient_record g g' r fv fe hv he ha hb,constant_record,
      obj_record fv fe c π c' π' hc hp,(mapRow_inj hv he).eq_iff]

omit [DecidableEq V] [DecidableEq E] in
private theorem rootB_record {V' E' : Type} (fv : V → V') (fe : E → E')
    (c : E → ℚ) (π : V → ℚ) (c' : E' → ℚ) (π' : V' → ℚ)
    (hc : ∀ e, c' (fe e) = c e) (hp : ∀ v, π' (fv v) = π v) (i : RootRow V E) :
    rootB c' π' (mapRootRow fv fe i) = rootB c π i := by
  rcases i with i | j | u <;> simp [rootB,affineB,mapRootRow,lpB,constant_record,
    obj_record fv fe c π c' π' hc hp]

/-- Compilation of raw graph records gives exactly the abstract affine LP,
in the indicated order, for any injective vertex and edge IDs. -/
theorem compileTable_encodeGraph
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ) (k : ℕ)
    (vid : V → ℕ) (eid : E → ℕ) (vs : List V) (es : List E)
    (hv : Function.Injective vid) (he : Function.Injective eid) :
    compileTable (encodeGraph g r c π k vid eid vs es) =
      affineTape (rootA g r c π) (rootB c π) k (typedVars vs es) (typedRows vs es) := by
  let fv := vertexRecord vid π
  let fe := edgeRecord g vid eid c π
  let z := encodeGraph g r c π k vid eid vs es
  have hvs : z.2.2.1 = vs.map fv := rfl
  have hes : z.2.2.2 = es.map fe := rfl
  have hv' : Function.Injective fv := vertexRecord_inj vid π hv
  have he' : Function.Injective fe := edgeRecord_inj g vid eid c π he
  have hA := rootA_record g rawGraph r fv fe hv' he' (fun _ => rfl) (fun _ => rfl)
    c π rawCost rawPenalty (fun _ => rfl) (fun _ => rfl)
  have hB := rootB_record fv fe c π rawCost rawPenalty (fun _ => rfl) (fun _ => rfl)
  change compileTable z = _
  unfold compileTable table affineTape
  rw [affineVars_map z vs es fv fe hvs hes,affineRows_map z vs es fv fe hvs hes]
  simp only [List.length_map,List.map_map,Function.comp_def]
  change (k, (typedVars vs es).length, _) = _
  congr 2
  apply List.map_congr_left
  intro i _
  rw [hB]
  congr 1
  apply List.map_congr_left
  intro j _
  exact hA i j

omit [DecidableEq V] [DecidableEq E] in
/-- The native solver's coordinate list starts with edge values, followed
by vertex values; the remaining entries are auxiliary flows and certificates.
This allows the necessary primal values to be extracted by list splitting
rather than solving another LP. -/
theorem typedVars_primal_prefix (vs : List V) (es : List E) (z : RootVar V E → ℚ) :
    let p : Var V E → ℚ := fun j => z (.inl j)
    ∃ tail, (typedVars vs es).map z =
      es.map (xcoord p) ++ vs.map (ycoord p) ++ tail := by
  dsimp only
  unfold typedVars typedVar both
  simp only [List.map_append,List.map_map,Function.comp_def,List.append_assoc]
  exact ⟨_, rfl⟩

omit [DecidableEq V] [DecidableEq E] in
theorem typedVars_primal_take (vs : List V) (es : List E) (z : RootVar V E → ℚ) :
    let p : Var V E → ℚ := fun j => z (.inl j)
    ((typedVars vs es).map z).take es.length = es.map (xcoord p) ∧
      (((typedVars vs es).map z).drop es.length).take vs.length = vs.map (ycoord p) := by
  dsimp only
  obtain ⟨tail,ht⟩ := typedVars_primal_prefix vs es z
  rw [ht, List.append_assoc]
  simp

variable [Fintype V] [Fintype E]

/-- The raw input graph-tape compilation and native WTAP solver provide
exact rational cut-LP optimality, comparing to arbitrary real feasible points. -/
theorem solveGraphTape_spec
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ) (k : ℕ)
    (vid : V → ℕ) (eid : E → ℕ) (vs : List V) (es : List E)
    (hv : Function.Injective vid) (he : Function.Injective eid)
    (hvn : vs.Nodup) (hen : es.Nodup) (hva : ∀ v, v ∈ vs) (hea : ∀ e, e ∈ es)
    (hk : 1 ≤ k) (hc : ∀ e, RatBits k (c e)) (hp : ∀ v, RatBits k (π v))
    (hcn : ∀ e, 0 ≤ c e) (hpn : ∀ v, 0 ≤ π v) :
    ∃ z, solveAffineTape (compileTable (encodeGraph g r c π k vid eid vs es)) =
        (true, (typedVars vs es).map z) ∧
      let p : Var V E → ℚ := fun j => z (.inl j)
      Model.Feasible g r (xcoord p) (ycoord p) ∧
        ∀ x' y', Model.RealFeasible g r x' y' →
          (Model.lp c π (ycoord p) (xcoord p) : ℝ) ≤ realLP c π y' x' := by
  rw [compileTable_encodeGraph g r c π k vid eid vs es hv he]
  exact solveAffineTape_root_spec g r c π k hk hc hp hcn hpn (typedVars vs es) (typedRows vs es)
    (typedVars_nodup vs es hvn hen) (typedVars_all vs es hva hea)
    (typedRows_nodup vs es hvn hen) (typedRows_all vs es hva hea)

#print axioms compileTable_encodeGraph
#print axioms solveGraphTape_spec

end PCTSP.CompactLPSolverV8.GraphTape
