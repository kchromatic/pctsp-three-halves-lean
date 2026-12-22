module

public import PCTSP.RoutingClusterV13
public import PCTSP.RuntimeOrderedV10

@[expose] public section

/-! Explicit route blocks in the original order of the demands.
Repeated equal pairs consume distinct occurrences. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}
variable {ps qs rs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}
variable {π : V → ℚ} {ρ δ : ℚ}
variable {j u m : V × V → ℕ} {a b x y : V} {e : V × V} {A X : Finset V}
variable {I B : Finset V} {h k : ℕ} {β : ℚ} {cities : List V}

open RuntimeOrdered (PartRoutes)

abbrev Blocks (V : Type) := List (List V)

theorem blocks_append {xs ys : Blocks V}
    (l : PartRoutes ps xs X u) (r : PartRoutes qs ys Y v) :
    PartRoutes (ps ++ qs) (xs ++ ys) (X ∪ Y) (u+v) := by
  induction l with
  | nil => simpa
  | cons w _ ih =>
    rw [union_assoc,add_assoc]
    exact .cons w ih

def takeBlock (e : V × V) : List (V × V) → Blocks V → List V × Blocks V
  | p::ps, x::xs =>
    if p = e then (x,xs)
    else let v := takeBlock e ps xs; (v.1,x::v.2)
  | _, _ => ([],[])

def reorder : List (V × V) → List (V × V) → Blocks V → Blocks V
  | [],_,_ => []
  | p::ps,qs,xs =>
    let v := takeBlock p qs xs
    v.1 :: reorder ps (qs.erase p) v.2

theorem takeBlock_spec {xs : Blocks V} (p : PartRoutes ps xs W n) (he : e ∈ ps) :
    PartRoutes (e::ps.erase e)
      ((takeBlock e ps xs).1 :: (takeBlock e ps xs).2) W n := by
  induction p with
  | nil => simp at he
  | @cons a b mid ps is X k m w _ ih =>
    by_cases h : (a,b) = e
    · subst e
      simp only [takeBlock,ite_true,List.erase_cons_head]
      exact .cons w ‹_›
    · specialize ih ((List.mem_cons.mp he).resolve_left (Ne.symm h))
      simp only [takeBlock,ite_eq_right h,List.erase_cons_tail (a := e) (b := (a,b)) (by simp [h])]
      obtain ⟨c,d⟩ := e
      cases ih with
      | cons w' tail =>
        rw [union_left_comm,add_left_comm]
        exact .cons w' (.cons w tail)

theorem reorder_spec {xs : Blocks V} (hp : ps.Perm qs) (p : PartRoutes qs xs W n) :
    PartRoutes ps (reorder ps qs xs) W n := by
  induction ps generalizing qs xs W n with
  | nil =>
    have : qs = [] := List.eq_nil_of_length_eq_zero (by rw [← hp.length_eq]; simp)
    subst qs
    cases p
    exact .nil
  | cons a ps ih =>
    have ht := hp.erase a
    rw [List.erase_cons_head] at ht
    have h := takeBlock_spec p (hp.mem_iff.mp (List.mem_cons_self (a := a) (l := ps)))
    obtain ⟨s,t⟩ := a
    rw [reorder]
    cases h with
    | cons w tail => exact .cons w (ih ht tail)

end PCTSP.RoutingReduction
