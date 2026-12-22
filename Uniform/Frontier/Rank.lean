module

public import Uniform.Frontier.Cuts
public import Uniform.Frontier.RootSpec

@[expose] public section


/-!
Two uses of the same stable ranking procedure are vertex order by depth
and link order by birth. A rank counts smaller (score, original index)
pairs. The tables store unary ranks and unary scores.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time Finset

def earlier (ds : List ℕ) (u v : ℕ) :=
  let a := ds.getD u 0
  let b := ds.getD v 0
  decide (a < b) || (decide (a = b) && decide (u < v))

def position (ds : List ℕ) (v : ℕ) :=
  ((List.range ds.length).filter fun u => earlier ds u v).length

def ranks (ds : List ℕ) := (List.range ds.length).map (position ds)

theorem tab_get {α : Type} {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

theorem earlier_spec {n : ℕ} (d : Fin n → ℕ) (u v : Fin n) :
    earlier (List.ofFn d) u.val v.val = true ↔ Root.before d u v := by
  simp only [earlier,tab_get,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Root.before,Fin.lt_def]

theorem position_spec {n : ℕ} (d : Fin n → ℕ) (v : Fin n) :
    position (List.ofFn d) v.val = Root.number d v := by
  have eq : List.range n = List.ofFn (@Fin.val n) := by
    simpa using (Codec.tabulate (n := n) (f := id) (g := Fin.val) (fun _ => rfl))
  rw [position,List.length_ofFn,eq,← List.countP_eq_length_filter,List.countP_ofFn,Root.number]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_univ,true_and,earlier_spec]

theorem ranks_spec {n : ℕ} (d : Fin n → ℕ) :
    ranks (List.ofFn d) = List.ofFn (Root.number d) := by
  rw [ranks,List.length_ofFn]
  exact Codec.tabulate (position_spec d)

open Turing.MultiTapeTM ComputableInPolyTime

abbrev scoresEnc := encList encUnary

theorem earlier_time {γ : Type} {src : γ ↪ Tape} {ds : γ → List ℕ} {u v : γ → ℕ}
    (hd : ComputableInPolyTime ds src scoresEnc)
    (hu : ComputableInPolyTime u src encUnary) (hv : ComputableInPolyTime v src encUnary) :
    ComputableInPolyTime (fun x => earlier (ds x) (u x) (v x)) src encBool := by
  have a := listGetDWithInput hd hu 0
  have b := listGetDWithInput hd hv 0
  have tie := bool_and.comp ((a.decide_eq' b).prod (unary_lt.comp (hu.prod hv)))
  exact bool_or.comp ((unary_lt.comp (a.prod b)).prod tie)

theorem position_time : ComputableInPolyTime (fun z : List ℕ × ℕ => position z.1 z.2)
    (encProd scoresEnc encUnary) encUnary := by
  have ds := fst scoresEnc encUnary
  have z := fst (encProd scoresEnc encUnary) encUnary
  have h := earlier_time (ds.comp z) (snd _ _) z.snd'
  have smaller := filterWithInput (test := fun x : List ℕ × ℕ => fun u => earlier x.1 u x.2)
    (range.comp ((length_list encUnary).comp ds)) h
  exact (length_list encUnary).comp smaller

theorem ranks_time : ComputableInPolyTime ranks scoresEnc scoresEnc :=
  listTabulate (g := position) (length_list encUnary) position_time

#print axioms ranks_spec
#print axioms ranks_time
end WTAP.Frontier.Raw
