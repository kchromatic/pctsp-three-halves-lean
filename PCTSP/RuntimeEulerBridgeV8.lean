module

public import PCTSP.RuntimeEulerV8
public import PCTSP.RuntimeOddCutSpecV8

@[expose] public section

namespace PCTSP.RuntimeEuler
open WTAP.Frontier.Flow Finset PCTSP.Model
open PCTSP.RuntimeOddCut (asWTAP)
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
variable (g : PCTSP.Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)

def net : Net := encode (asWTAP g (∅ : Finset V) (by simp)) (fun _ => 0) v k

def packN (w : E → ℕ) : List ℕ := List.ofFn (w ∘ k.symm)

def packRoute (p : ExecutableEulerV8.Route V E) : Route := p.map fun a => ((k a.1).val,(v a.2).val)

def packArc (a : E × V) : Arc := ((k a.1).val,(v a.2).val)

def order : List E := List.ofFn k.symm

@[simp] theorem packN_get (w : E → ℕ) (e : E) :
    (packN k w).getD (k e).val 0 = w e := by simp [packN,Function.comp_apply]

@[simp] theorem net_length : (net g v k).2.length = m := encode_length _ _ _ _

theorem raw_next_scan (w : E → ℕ) (r : V) (es : List E) :
    ((es.map fun e => (k e).val).find? (incident (net g v k,(packN k w,(v r).val)))).map
      (arrival (net g v k,(packN k w,(v r).val))) =
    (ExecutableEulerV8.next g w r es).map (packArc v k) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hh : record (net g v k) (k e).val =
        (((v (g.a e)).val,(v (g.b e)).val),0) := by simp [net,record_spec,asWTAP]
    simp only [List.map_cons,List.find?_cons,incident,arrival,packN_get,hh,ExecutableEulerV8.next,packArc]
    by_cases hw : 0 < w e <;> by_cases ha : g.a e = r <;> by_cases hb : g.b e = r <;>
      simp [hw,ha,hb,← Fin.ext_iff] at * <;> first | assumption | simp [arrival,packArc,hh,← Fin.ext_iff,ha,hb] <;> tauto

theorem order_range : ((order k).map fun e => (k e).val) = List.range m := by
  simp only [order,List.map_ofFn]
  have hh : (List.range m).map id = List.ofFn ((fun e => (k e).val) ∘ k.symm) := by
    apply WTAP.Frontier.Codec.tabulate
    intro i
    simp
  simpa using hh.symm

theorem next_spec (w : E → ℕ) (r : V) :
    next (net g v k,(packN k w,(v r).val)) =
      (ExecutableEulerV8.next g w r (order k)).map (packArc v k) := by
  unfold next nextIndex
  rw [net_length,← order_range k]
  exact raw_next_scan g v k w r (order k)

theorem used_spec (p : ExecutableEulerV8.Route V E) (e : E) :
    used (packRoute v k p) (k e).val = ExecutableEulerV8.counts p e := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨i,u⟩ := a
    simp only [used,packRoute,List.map_cons,List.filter_cons] at ih ⊢
    simp only [ExecutableEulerV8.counts,Pi.add_apply,unitEdge]
    by_cases he : i = e
    · subst i; simp [ih,Nat.add_comm]
    · have hne : e ≠ i := Ne.symm he
      simp [← Fin.ext_iff,he,hne,ih]

theorem residual_spec (w : E → ℕ) (p : ExecutableEulerV8.Route V E) :
    residual (packN k w) (packRoute v k p) = packN k (ExecutableEulerV8.residual w p) := by
  unfold residual
  rw [show (packN k w).length = m by simp [packN]]
  unfold packN
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  change (packN k w).getD (k e).val 0 - used (packRoute v k p) (k e).val = _
  rw [packN_get,used_spec]
  simp [ExecutableEulerV8.residual,Function.comp_apply]

theorem residual_append_single (w : E → ℕ) (p : ExecutableEulerV8.Route V E) (a : E × V) :
    ExecutableEulerV8.residual w (p ++ [a]) = ExecutableEulerV8.dec (ExecutableEulerV8.residual w p) a.1 := by
  funext e
  simp [ExecutableEulerV8.residual,ExecutableEulerV8.dec,ExecutableEulerV8.counts_append,ExecutableEulerV8.counts,Nat.sub_sub]

theorem trail_acc_spec (w : E → ℕ) (u : V) (p : ExecutableEulerV8.Route V E) (f : ℕ) :
    (((trailStep (net g v k,packN k w))^[f]) ((v u).val,packRoute v k p)).2 =
      packRoute v k (p ++ ExecutableEulerV8.trail g (order k) f u (ExecutableEulerV8.residual w p)) := by
  induction f generalizing u p with
  | zero => simp [ExecutableEulerV8.trail]
  | succ f ih =>
    rw [Function.iterate_succ_apply]
    have hn : next (net g v k,(residual (packN k w) (packRoute v k p),(v u).val)) =
        (ExecutableEulerV8.next g (ExecutableEulerV8.residual w p) u (order k)).map (packArc v k) := by
      rw [residual_spec,next_spec]
    cases h : ExecutableEulerV8.next g (ExecutableEulerV8.residual w p) u (order k) with
    | none =>
      have hh : trailStep (net g v k,packN k w) ((v u).val,packRoute v k p) =
          ((v u).val,packRoute v k p) := by
        simp [trailStep,hn,h]
      rw [hh,ih]
      cases f <;> simp [ExecutableEulerV8.trail,h]
    | some a =>
      obtain ⟨e,t⟩ := a
      have hh : trailStep (net g v k,packN k w) ((v u).val,packRoute v k p) =
          ((v t).val,packRoute v k (p ++ [(e,t)])) := by
        simp only [trailStep,hn,h,Option.map_some,packArc]
        simp [packRoute]
      rw [hh,ih,residual_append_single]
      simp [ExecutableEulerV8.trail,h,List.append_assoc]

theorem trail_spec (w : E → ℕ) (r : V) (f : ℕ) :
    trail ((net g v k,packN k w),((v r).val,f)) =
      packRoute v k (ExecutableEulerV8.trail g (order k) f r w) := by
  have hh := trail_acc_spec g v k w r [] f
  have hres : ExecutableEulerV8.residual w ([] : ExecutableEulerV8.Route V E) = w := by
    funext e
    simp [ExecutableEulerV8.residual,ExecutableEulerV8.counts]
  simpa [trail,packRoute,hres] using hh

/-- A recursive view of the same raw route occurrence scan. -/
def choose (test : ℕ → Bool) (r : ℕ) : Route → Option ℕ
  | [] => if test r then some 0 else none
  | a::p => if test r then some 0 else (choose test a.2 p).map (·+1)

theorem vertexAt_cons (r : ℕ) (a : Arc) (p : Route) (j : ℕ) :
    vertexAt r (a::p) (j+1) = vertexAt a.2 p j := by
  cases j <;> simp [vertexAt,List.getD_cons_succ]

theorem choose_spec (test : ℕ → Bool) (r : ℕ) (p : Route) :
    (List.range (p.length+1)).find? (fun j => test (vertexAt r p j)) = choose test r p := by
  induction p generalizing r with
  | nil => simp [choose,vertexAt]
  | cons a p ih =>
    rw [List.range_succ_eq_map]
    simp only [List.find?_cons,show vertexAt r (a::p) 0 = r by simp [vertexAt],choose]
    cases h : test r with
    | true => simp [h]
    | false =>
      simp only [h,Bool.false_eq_true,ite_false,List.find?_map,List.length_cons]
      rw [← ih a.2]
      have hfun : (fun j => test (vertexAt r (a::p) j)) ∘ Nat.succ =
          fun j => test (vertexAt a.2 p j) := by
        funext j
        exact congrArg test (vertexAt_cons r a p j)
      rw [hfun]

theorem pickIndex_choose (x : TrailInput) (p : Route) :
    pickIndex x p = choose (fun r => (next (x.1.1,(residual x.1.2 p,r))).isSome) x.2.1 p :=
  choose_spec (fun r => (next (x.1.1,(residual x.1.2 p,r))).isSome) x.2.1 p

theorem choose_typed (w : E → ℕ) (r : V) (p : ExecutableEulerV8.Route V E) :
    let j := choose (fun r => (next (net g v k,(packN k w,r))).isSome) (v r).val (packRoute v k p)
    match j with
    | none => ExecutableEulerV8.pickVertex g (order k) w r p = none
    | some j => ∃ u,
      ExecutableEulerV8.pickVertex g (order k) w r p = some u ∧
      vertexAt (v r).val (packRoute v k p) j = (v u).val ∧
      ∀ q : ExecutableEulerV8.Route V E, spliceAt (packRoute v k p) (packRoute v k q) j =
        packRoute v k (ExecutableEulerV8.splice u q r p) := by
  have eqtest (r : V) : (next (net g v k,(packN k w,(v r).val))).isSome =
      (ExecutableEulerV8.next g w r (order k)).isSome := by rw [next_spec,Option.isSome_map]
  induction p generalizing r with
  | nil =>
    simp only [packRoute,List.map_nil,choose,eqtest,ExecutableEulerV8.pickVertex]
    cases ht : (ExecutableEulerV8.next g w r (order k)).isSome with
    | true =>
      simp only [ht,ite_true]
      exact ⟨r,rfl,by simp [vertexAt],fun q => by simp [spliceAt,ExecutableEulerV8.splice,packRoute]⟩
    | false => simp [ht]
  | cons a p ih =>
    obtain ⟨e,t⟩ := a
    have ep : packRoute v k ((e,t)::p) = ((k e).val,(v t).val)::packRoute v k p := rfl
    simp only [ep,choose,eqtest,ExecutableEulerV8.pickVertex]
    cases ht : (ExecutableEulerV8.next g w r (order k)).isSome with
    | true =>
      simp only [ht,ite_true]
      exact ⟨r,rfl,by simp [vertexAt],fun q => by simp [spliceAt,ExecutableEulerV8.splice,packRoute]⟩
    | false =>
      simp only [ht,Bool.false_eq_true,ite_false]
      have hh := ih t
      dsimp only at hh
      cases h : choose (fun r => (next (net g v k,(packN k w,r))).isSome)
          (v t).val (packRoute v k p) with
      | none =>
        rw [h] at hh
        exact hh
      | some j =>
        rw [h] at hh
        obtain ⟨u,hu,ha,hq⟩ := hh
        have hne : r ≠ u := by
          intro hru
          subst u
          obtain ⟨_,hs⟩ := ExecutableEulerV8.pick_some t p hu
          rw [hs] at ht
          contradiction
        change ∃ _, _
        refine ⟨u,hu,?_,?_⟩
        · change vertexAt (v r).val ((↑(k e),↑(v t))::packRoute v k p) (j+1) = _
          rw [vertexAt_cons]
          exact ha
        · intro q
          have h := hq q
          simp only [spliceAt,packRoute,ExecutableEulerV8.splice,hne,ite_false,List.map_cons,
            List.take_succ_cons,List.drop_succ_cons,List.cons_append] at h ⊢
          exact congrArg (List.cons ((k e).val,(v t).val)) h

theorem trail_saturates (w : E → ℕ) (r : V) (l extra : ℕ)
    (hl : ExecutableEulerV8.total w ≤ l) :
    ExecutableEulerV8.trail g (order k) (l+extra) r w =
      ExecutableEulerV8.trail g (order k) l r w := by
  induction l generalizing w r with
  | zero =>
    have hz : ∀ e, w e = 0 := by
      intro e
      have hh : w e ≤ ExecutableEulerV8.total w :=
        single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ e)
      omega
    have hh : ExecutableEulerV8.next g w r (order k) = none := by
      unfold order
      generalize List.ofFn k.symm = es
      induction es with
      | nil => rfl
      | cons e es ih => simp [ExecutableEulerV8.next,hz,ih]
    cases extra <;> simp [ExecutableEulerV8.trail,hh]
  | succ l ih =>
    rw [show l+1+extra = (l+extra)+1 by omega,ExecutableEulerV8.trail,ExecutableEulerV8.trail]
    cases h : ExecutableEulerV8.next g w r (order k) with
    | none => rfl
    | some a =>
      obtain ⟨e,t⟩ := a
      have hh := ExecutableEulerV8.total_dec w e (ExecutableEulerV8.next_some h).1
      change (e,t)::ExecutableEulerV8.trail g (order k) (l+extra) t (ExecutableEulerV8.dec w e) = _
      rw [ih (ExecutableEulerV8.dec w e) t (by omega)]

theorem order_all (e : E) : e ∈ order k := by
  simp [order,List.mem_ofFn]
  exact ⟨k e,by simp⟩

theorem completeStep_spec (w : E → ℕ) (r : V) (p : ExecutableEulerV8.Route V E) (f : ℕ)
    (hf : ExecutableEulerV8.total (ExecutableEulerV8.residual w p) ≤ f) :
    completeStep ((net g v k,packN k w),((v r).val,f)) (packRoute v k p) =
      packRoute v k (ExecutableEulerV8.complete g (order k) r w 1 p) := by
  unfold completeStep
  rw [pickIndex_choose]
  simp only [residual_spec]
  have h := choose_typed g v k (ExecutableEulerV8.residual w p) r p
  dsimp only at h
  cases hj : choose (fun r => (next (net g v k,(packN k (ExecutableEulerV8.residual w p),r))).isSome)
      (v r).val (packRoute v k p) with
  | none =>
    rw [hj] at h
    simp [ExecutableEulerV8.complete,h]
  | some j =>
    rw [hj] at h
    obtain ⟨u,hu,hv,hs⟩ := h
    simp only [ExecutableEulerV8.complete,hu]
    change spliceAt (packRoute v k p)
      (trail ((net g v k,packN k (ExecutableEulerV8.residual w p)),
        (vertexAt (v r).val (packRoute v k p) j,f))) j = _
    rw [hv,trail_spec]
    have he : f = ExecutableEulerV8.total (ExecutableEulerV8.residual w p) +
        (f - ExecutableEulerV8.total (ExecutableEulerV8.residual w p)) := by omega
    conv_lhs => rw [he]
    rw [trail_saturates (g := g) (k := k) _ _ _ _ le_rfl,hs]


theorem complete_one_counts (w : E → ℕ) (r : V) (p : ExecutableEulerV8.Route V E)
    (hp : ExecutableEulerV8.counts p ≤ w) :
    ExecutableEulerV8.counts (ExecutableEulerV8.complete g (order k) r w 1 p) ≤ w := by
  simp only [ExecutableEulerV8.complete]
  let z := ExecutableEulerV8.residual w p
  cases h : ExecutableEulerV8.pickVertex g (order k) z r p with
  | none => simpa [show ExecutableEulerV8.pickVertex g (order k) (ExecutableEulerV8.residual w p) r p = none from h] using hp
  | some u =>
    obtain ⟨hu,_⟩ := ExecutableEulerV8.pick_some r p h
    obtain ⟨_,hq,_⟩ := ExecutableEulerV8.trail_spec (g := g)
      (order_all k) (ExecutableEulerV8.total z) u z le_rfl
    change ExecutableEulerV8.counts (ExecutableEulerV8.splice u
      (ExecutableEulerV8.trail g (order k) (ExecutableEulerV8.total z) u z) r p) ≤ w
    rw [ExecutableEulerV8.splice_counts _ _ _ _ hu]
    intro e
    have hh := congrFun (ExecutableEulerV8.residual_add w p hp) e
    exact (Nat.add_le_add_left (hq e) _).trans_eq hh

theorem complete_succ_one (w : E → ℕ) (r : V) (p : ExecutableEulerV8.Route V E) (i : ℕ) :
    ExecutableEulerV8.complete g (order k) r w (i+1) p =
      ExecutableEulerV8.complete g (order k) r w i (ExecutableEulerV8.complete g (order k) r w 1 p) := by
  simp only [ExecutableEulerV8.complete]
  cases h : ExecutableEulerV8.pickVertex g (order k) (ExecutableEulerV8.residual w p) r p with
  | some u => rfl
  | none =>
    cases i <;> simp [ExecutableEulerV8.complete,h]

theorem complete_iterate_spec (w : E → ℕ) (r : V) (p : ExecutableEulerV8.Route V E) (f i : ℕ)
    (hp : ExecutableEulerV8.counts p ≤ w) (hf : ExecutableEulerV8.total w ≤ f) :
    (completeStep ((net g v k,packN k w),((v r).val,f)))^[i] (packRoute v k p) =
      packRoute v k (ExecutableEulerV8.complete g (order k) r w i p) := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have hh := ExecutableEulerV8.total_residual_add w p hp
    rw [completeStep_spec g v k w r p f (by omega),ih _ (complete_one_counts g k w r p hp)]
    exact congrArg (packRoute v k) (complete_succ_one g k w r p i).symm

/-- Exact refinement of the full encoded decoder at canonical total
multiplicity fuel. Combined with `decode_time`, this identifies a
certified polynomial-time raw implementation of the earlier tour decoder. -/
theorem decode_spec (w : E → ℕ) (r : V) :
    decode ((net g v k,packN k w),((v r).val,ExecutableEulerV8.total w)) =
      packRoute v k (ExecutableEulerV8.decode g (order k) r w) :=
  complete_iterate_spec g v k w r [] _ _ (fun _ => Nat.zero_le _) le_rfl

/-- The fuel can instead be selected directly from the input edge count,
giving a polynomial-time routine without summing the multiplicities. -/
theorem decode_four_spec (B J F : Finset E) (r : V) :
    decode ((net g v k,packN k (Model.mult B J F)),((v r).val,4*m)) =
      packRoute v k (ExecutableEulerV8.complete g (order k) r (Model.mult B J F) (4*m) []) := by
  have hh : Fintype.card E = m := Fintype.card_congr k |>.trans (Fintype.card_fin m)
  have hc := ExecutableEulerV8.total_le_of_bound (Model.mult B J F) 4
    (ExecutableEulerV8.mult_le_four B J F)
  rw [hh,Nat.mul_comm] at hc
  exact complete_iterate_spec g v k _ r [] _ _ (fun _ => Nat.zero_le _) hc

/-- The internally selected fuel is sufficient: the raw output encodes
an actual closed walk, with exactly the specified visited vertices and
multiplicities. This theorem concerns the same function as
`decodePCTSP_time`. -/
theorem decodePCTSP_spec (B J F : Finset E) (r : V) (W : Finset V)
    (d : Model.Tour g r W (Model.mult B J F)) :
    ∃ p : ExecutableEulerV8.Route V E,
      decodePCTSP (net g v k,(packN k (Model.mult B J F),(v r).val)) =
        packRoute v k p ∧
      ExecutableEulerV8.Valid g r p ∧ ExecutableEulerV8.finish r p = r ∧
      ExecutableEulerV8.visits r p = W ∧ ExecutableEulerV8.counts p = Model.mult B J F ∧
      p.length ≤ 4*m := by
  have hh : Fintype.card E = m := Fintype.card_congr k |>.trans (Fintype.card_fin m)
  have hc := ExecutableEulerV8.total_le_of_bound (Model.mult B J F) 4
    (ExecutableEulerV8.mult_le_four B J F)
  rw [hh,Nat.mul_comm] at hc
  have hres : ExecutableEulerV8.residual (Model.mult B J F) ([] : ExecutableEulerV8.Route V E) =
      Model.mult B J F := by
    funext e
    simp [ExecutableEulerV8.residual,ExecutableEulerV8.counts]
  obtain ⟨hp,hfin,hcnt,hv⟩ := ExecutableEulerV8.complete_spec d (order_all k)
    (4*m) [] trivial rfl (fun _ => Nat.zero_le _) (hres.symm ▸ hc)
  let p := ExecutableEulerV8.complete g (order k) r (Model.mult B J F) (4*m) []
  refine ⟨p,?_,hp,hfin,hv,hcnt,?_⟩
  · simp only [decodePCTSP,net_length]
    exact decode_four_spec g v k B J F r
  · rw [← ExecutableEulerV8.total_counts p,hcnt]
    exact hc

#print axioms decodePCTSP_spec
#print axioms decode_spec
#print axioms decode_four_spec
end PCTSP.RuntimeEuler
