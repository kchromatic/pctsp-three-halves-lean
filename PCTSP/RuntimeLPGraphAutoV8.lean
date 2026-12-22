module

public import PCTSP.RuntimeLPGraphSpecV8

@[expose] public section

/-!
Native LP solver on graph records without an externally supplied magnitude
bound. The unary budget is one more than the length of the *actual* binary
input. It dominates the binary rational widths while remaining linear in
the original tape length. The returned primal lists may omit all the
auxiliary certificate coordinates.
-/

namespace PCTSP.CompactLPSolverV8.GraphTape

open Model CompactRootFlowV7 Turing.MultiTapeTM ComputableInPolyTime

abbrev BareInput := Vertex × (List Vertex × List Edge)
abbrev bareInputEnc := encProd vertexEnc (encProd (encList vertexEnc) (encList edgeEnc))

def bitBudget (p : BareInput) : ℕ := (bareInputEnc p).length + 1

theorem bitBudget_time : ComputableInPolyTime bitBudget bareInputEnc encUnary := by
  have raw : ComputableInPolyTime (fun z => bareInputEnc z) bareInputEnc encBits := .of_eq fun _ => rfl
  exact unary_add' ((length encBool).comp raw) (const 1)

theorem bitBudget_pos (p : BareInput) : 1 ≤ bitBudget p := by
  simp [bitBudget]

def addBudget (p : BareInput) : Input := (bitBudget p,p)

theorem addBudget_time : ComputableInPolyTime addBudget bareInputEnc inputEnc :=
  bitBudget_time.prod id'

def solveGraphAuto (p : BareInput) : Bool × List ℚ := solveGraph (addBudget p)

theorem solveGraphAuto_time : ComputableInPolyTime solveGraphAuto bareInputEnc
    (encProd encBool (encList encRat)) :=
  solveGraph_time.comp addBudget_time

private theorem ratBits_of_length (q : ℚ) (k : ℕ) (h : (encRat q).length ≤ k) :
    RatBits k q := by
  have hk : 2^(encRat q).length ≤ 2^k := Nat.pow_le_pow_right (by decide) h
  exact ⟨(natAbs_num_lt_two_pow_length_encRat q).le.trans hk,
    (den_lt_two_pow_length_encRat q).le.trans hk⟩

private theorem vertex_length (p : BareInput) (v : Vertex) (hv : v ∈ p.2.1) :
    (encRat (rawPenalty v)).length ≤ (bareInputEnc p).length := by
  exact (length_le_encProd_right encNat encRat v).trans
    ((length_le_encList_of_mem vertexEnc hv).trans
      ((length_le_encProd_left (encList vertexEnc) (encList edgeEnc) p.2).trans
        (length_le_encProd_right vertexEnc (encProd (encList vertexEnc) (encList edgeEnc)) p)))

private theorem edge_length (p : BareInput) (e : Edge) (he : e ∈ p.2.2) :
    (encRat (rawCost e)).length ≤ (bareInputEnc p).length := by
  exact (length_le_encProd_right vertexEnc encRat e.2.2).trans
    ((length_le_encProd_right vertexEnc (encProd vertexEnc encRat) e.2).trans
      ((length_le_encProd_right encNat (encProd vertexEnc (encProd vertexEnc encRat)) e).trans
      ((length_le_encList_of_mem edgeEnc he).trans
        ((length_le_encProd_right (encList vertexEnc) (encList edgeEnc) p.2).trans
          (length_le_encProd_right vertexEnc (encProd (encList vertexEnc) (encList edgeEnc)) p)))))

theorem penalty_budget (p : BareInput) (v : Vertex) (hv : v ∈ p.2.1) :
    RatBits (bitBudget p) (rawPenalty v) :=
  ratBits_of_length _ _ ((vertex_length p v hv).trans (Nat.le_succ _))

theorem cost_budget (p : BareInput) (e : Edge) (he : e ∈ p.2.2) :
    RatBits (bitBudget p) (rawCost e) :=
  ratBits_of_length _ _ ((edge_length p e he).trans (Nat.le_succ _))

/-- The reduced solver exposes exactly the edge and vertex coordinate vectors,
in input order, while preserving the success bit. -/
def solveGraphPrimal (p : BareInput) : Bool × (List ℚ × List ℚ) :=
  let ans := solveGraphAuto p
  let m := p.2.2.length
  (ans.1,(ans.2.take m,(ans.2.drop m).take p.2.1.length))

theorem solveGraphPrimal_time : ComputableInPolyTime solveGraphPrimal bareInputEnc
    (encProd encBool (encProd (encList encRat) (encList encRat))) := by
  unfold solveGraphPrimal
  have m := length_list' (snd _ _).snd' (encIn := bareInputEnc)
  have n := length_list' (snd _ _).fst' (encIn := bareInputEnc)
  exact solveGraphAuto_time.fst'.prod ((listTakeWithInput solveGraphAuto_time.snd' m).prod
    (listTakeWithInput (listDropWithInput solveGraphAuto_time.snd' m) n))

variable {V E : Type}

def encodeBareGraph (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (vid : V → ℕ) (eid : E → ℕ) (vs : List V) (es : List E) : BareInput :=
  (encodeGraph g r c π 0 vid eid vs es).2

theorem addBudget_encodeBareGraph (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (vid : V → ℕ) (eid : E → ℕ) (vs : List V) (es : List E) :
    addBudget (encodeBareGraph g r c π vid eid vs es) =
      encodeGraph g r c π (bitBudget (encodeBareGraph g r c π vid eid vs es)) vid eid vs es := rfl

variable [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Exact optimum without an external coefficient-cap or magnitude premise. -/
theorem solveGraphAuto_spec
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (vid : V → ℕ) (eid : E → ℕ) (vs : List V) (es : List E)
    (hv : Function.Injective vid) (he : Function.Injective eid)
    (hvn : vs.Nodup) (hen : es.Nodup) (hva : ∀ v, v ∈ vs) (hea : ∀ e, e ∈ es)
    (hcn : ∀ e, 0 ≤ c e) (hpn : ∀ v, 0 ≤ π v) :
    ∃ z, solveGraphAuto (encodeBareGraph g r c π vid eid vs es) =
        (true, (typedVars vs es).map z) ∧
      let p : Var V E → ℚ := fun j => z (.inl j)
      Model.Feasible g r (xcoord p) (ycoord p) ∧
        ∀ x' y', Model.RealFeasible g r x' y' →
          (Model.lp c π (ycoord p) (xcoord p) : ℝ) ≤ realLP c π y' x' := by
  let p := encodeBareGraph g r c π vid eid vs es
  let k := bitBudget p
  have hc : ∀ e, RatBits k (c e) := by
    intro e
    change RatBits (bitBudget p) (rawCost (edgeRecord g vid eid c π e))
    exact cost_budget p _ (List.mem_map_of_mem (hea e))
  have hp : ∀ v, RatBits k (π v) := by
    intro v
    change RatBits (bitBudget p) (rawPenalty (vertexRecord vid π v))
    exact penalty_budget p _ (List.mem_map_of_mem (hva v))
  unfold solveGraphAuto
  rw [addBudget_encodeBareGraph]
  exact solveGraphTape_spec g r c π k vid eid vs es hv he hvn hen hva hea
    (bitBudget_pos p) hc hp hcn hpn

/-- Only the original rooted cut LP coordinates are needed by the
approximation algorithm: this executable output has the certified optimal
point, with no external bit budget. -/
theorem solveGraphPrimal_spec
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (vid : V → ℕ) (eid : E → ℕ) (vs : List V) (es : List E)
    (hv : Function.Injective vid) (he : Function.Injective eid)
    (hvn : vs.Nodup) (hen : es.Nodup) (hva : ∀ v, v ∈ vs) (hea : ∀ e, e ∈ es)
    (hcn : ∀ e, 0 ≤ c e) (hpn : ∀ v, 0 ≤ π v) :
    ∃ (x : E → ℚ) (y : V → ℚ),
      solveGraphPrimal (encodeBareGraph g r c π vid eid vs es) =
        (true,(es.map x,vs.map y)) ∧
      Model.Feasible g r x y ∧
        ∀ x' y', Model.RealFeasible g r x' y' →
          (Model.lp c π y x : ℝ) ≤ realLP c π y' x' := by
  obtain ⟨z,hz,hf,ho⟩ :=
    solveGraphAuto_spec g r c π vid eid vs es hv he hvn hen hva hea hcn hpn
  refine ⟨xcoord (fun j => z (.inl j)), ycoord (fun j => z (.inl j)), ?_, hf, ho⟩
  unfold solveGraphPrimal
  rw [hz]
  obtain ⟨hx,hy⟩ := typedVars_primal_take vs es z
  simp [encodeBareGraph,encodeGraph,hx,hy]

#print axioms bitBudget_time
#print axioms solveGraphAuto_time
#print axioms solveGraphAuto_spec
#print axioms solveGraphPrimal_time
#print axioms solveGraphPrimal_spec

end PCTSP.CompactLPSolverV8.GraphTape
