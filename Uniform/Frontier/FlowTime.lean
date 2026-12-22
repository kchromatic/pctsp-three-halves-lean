module

public import Uniform.Frontier.FlowSearchTime

@[expose] public section

/-!
Cost of backtracking and scaling on all inputs. Each layer stores at
most one arc from the input arc list. Each search prepends at most one
packet. The list of packet sizes contains twice the number of edges
for every bit position, independently of the size of the optimum.
-/
namespace WTAP.Frontier.Flow
open Turing.MultiTapeTM ComputableInPolyTime

theorem cursor_time : ComputableInPolyTime (fun z : Query × List Arc => cursor z.1 z.2)
    (encProd queryEnc pathEnc) encUnary := by
  have p := fst (encProd queryEnc pathEnc) arcEnc
  exact optionElimWithInput (body := fun (x : Query × List Arc) (a : Arc) => endpoint x.1.1 a)
    ((ComputableInPolyTime.head? arcEnc).comp (snd queryEnc pathEnc))
    (fst _ _).snd'.snd' (endpoint_time.comp (p.fst'.fst'.prod (snd _ _)))

theorem back_time :
    ComputableInPolyTime (fun w : (Search × List Arc) × ℕ => back w.1.1 w.1.2 w.2)
      (encProd (encProd searchEnc pathEnc) encUnary) pathEnc := by
  have p := fst (encProd searchEnc pathEnc) encUnary
  have x := cursor_time.comp (p.fst'.fst'.prod p.snd')
  have A := reach_time p.fst' (snd _ _)
  have f := pred_time p.fst' A x
  have b := fst (encProd (encProd searchEnc pathEnc) encUnary) arcEnc
  exact (listGetDWithInput A x false).ite p.snd'
    (optionElimWithInput (body := fun (z : (Search × List Arc) × ℕ) (a : Arc) => a :: z.1.2) f p.snd'
      ((cons arcEnc).comp ((snd _ _).prod b.fst'.snd')))

private def charge (g : Net) := (pathEnc (arcs g)).length * 2 + 1

private theorem back_bound (z : Search) (p : List Arc) (r : ℕ) :
    (pathEnc (back z p r)).length ≤ (pathEnc p).length + charge z.1.1 := by
  unfold back
  dsimp only
  split
  · exact Nat.le_add_right _ _
  cases he : pred? z (reach z r) (cursor z.1 p) with
  | none => exact Nat.le_add_right _ _
  | some a =>
    have h := length_le_encList_of_mem arcEnc (List.mem_of_find?_eq_some he)
    simp only [Option.elim_some,charge,pathEnc,length_encList,List.map_cons,List.sum_cons] at h ⊢
    omega

private theorem charge_bound {γ : Type} {src : γ ↪ List Bool} {g : γ → Net}
    (hg : ComputableInPolyTime g src netEnc) :
    PolyBounded (fun x => (src x).length) (fun x => charge (g x)) :=
  ((arcs_time.comp hg).polyBounded_length.mul (.const 2)).add (.const 1)

theorem route_time : ComputableInPolyTime route searchEnc pathEnc := by
  have z := id' (encIn := searchEnc)
  have rs := (listReverse encUnary).comp (range.comp z.fst'.fst'.fst')
  exact (listReverse arcEnc).comp
    (foldlWith_of_bounded_growth (step := back) z rs (const []) back_time
      (charge_bound z.fst'.fst') (fun a p i _ => back_bound a p i))

private theorem path_bound (z : Search) :
    (pathEnc (route z)).length ≤ z.1.1.1 * charge z.1.1 := by
  have h (xs : List ℕ) (p : List Arc) :
      (pathEnc (xs.foldl (back z) p)).length ≤
        (pathEnc p).length + xs.length * charge z.1.1 := by
    induction xs generalizing p with
    | nil => simp
    | cons i xs ih =>
      rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
      have hh := ih (back z p i)
      have := back_bound z p i
      omega
  have hl := h (List.range z.1.1.1).reverse []
  simpa [route,pathEnc,length_encList] using hl

theorem width_time : ComputableInPolyTime width netEnc encUnary :=
  binary_size.comp (Trimming.maximum_time.comp ((ComputableInPolyTime.map
    (snd (encProd encUnary encUnary) encNat)).comp (snd encUnary (encList edgeEnc))))

theorem scales_time : ComputableInPolyTime (fun g : Net => scales g.2.length (width g))
    netEnc (encList encNat) := by
  have m := (length_list edgeEnc).comp (snd encUnary (encList edgeEnc))
  have b := (listReverse encUnary).comp (range.comp (unary_succ.comp width_time))
  exact flatMapWithInput (f := fun (z : Net) i => List.replicate (2*z.2.length) (2^i : ℕ)) b
    (replicate (unary_mul' (const 2) (m.comp (fst _ _))) (binary_two_pow.comp (snd _ _)))

theorem send_time :
    ComputableInPolyTime (fun p : (Query × Ledger) × ℕ => send p.1.1 p.1.2 p.2)
      (encProd (encProd queryEnc ledgerEnc) encNat) ledgerEnc := by
  have a := fst (encProd queryEnc ledgerEnc) encNat
  have d := snd (encProd queryEnc ledgerEnc) encNat
  have z := a.fst'.prod (d.prod a.snd')
  exact (listGetDWithInput (shore_time.comp z) a.fst'.snd'.snd' false).ite
    ((cons packetEnc).comp ((d.prod (route_time.comp z)).prod a.snd')) a.snd'

theorem result_time : ComputableInPolyTime result queryEnc ledgerEnc := by
  have g := fst netEnc (encProd encUnary encUnary)
  have ds := scales_time.comp g
  have l := g.fst'.polyBounded.mul (charge_bound g)
  have b := ((ds.polyBounded_length.mul (.const 2)).add (.const 1)).add l
  refine foldlWith_of_bounded_growth (step := send) id' ds (const []) send_time
    ((b.mul (.const 2)).add (.const 1)) ?_
  intro q F d hd
  have hl := length_le_encList_of_mem encNat hd
  have hp := path_bound (q,d,F)
  unfold send
  dsimp only
  split
  · simp only [ledgerEnc,length_encList,List.map_cons,List.sum_cons,packetEnc,length_encProd,
      Function.comp_apply] at hl hp ⊢
    omega
  · exact Nat.le_add_right _ _

theorem cut_time : ComputableInPolyTime cut queryEnc maskEnc :=
  shore_time.comp (id'.prod ((const 1).prod result_time))

#print axioms cut_time
end WTAP.Frontier.Flow
