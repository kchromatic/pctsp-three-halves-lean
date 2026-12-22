module

public import PCTSP.RoutingSeparateV13

@[expose] public section

/-! Finite enumeration of all order-preserving splices with bounded
numbers of child demands. Both orientations of an edge label are retained. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}
variable {ps qs rs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}
variable {π : V → ℚ} {ρ δ : ℚ}
variable {j u m : V × V → ℕ} {a b x y : V} {e : V × V} {A X : Finset V}

structure Plan (ps : List (V × V)) where
  l : List (V × V)
  r : List (V × V)
  edge : V × V → ℕ
  ok : Weave ps l r edge

def zeroPlan : Plan ([] : List (V × V)) := ⟨[],[],0,.nil⟩

def whole (a b : V) (p : Plan ps) : List (Plan ((a,b)::ps)) :=
  [⟨(a,b)::p.l,p.r,p.edge,.left p.ok⟩,⟨p.l,(a,b)::p.r,p.edge,.right p.ok⟩]

def links (a x : V) (p : Plan ((y,b)::ps)) : List (Plan ((a,b)::ps)) :=
  [⟨(a,x)::p.l,p.r,unitEdge (x,y) + p.edge,.linkL (Or.inl ⟨rfl,rfl⟩) p.ok⟩,
   ⟨(a,x)::p.l,p.r,unitEdge (y,x) + p.edge,.linkL (Or.inr ⟨rfl,rfl⟩) p.ok⟩,
   ⟨p.l,(a,x)::p.r,unitEdge (x,y) + p.edge,.linkR (Or.inl ⟨rfl,rfl⟩) p.ok⟩,
   ⟨p.l,(a,x)::p.r,unitEdge (y,x) + p.edge,.linkR (Or.inr ⟨rfl,rfl⟩) p.ok⟩]

def plans (cities : List V) : (k : ℕ) → (ps : List (V × V)) → List (Plan ps)
  | _, [] => [zeroPlan]
  | 0, _::_ => []
  | k+1, (a,b)::ps =>
    (plans cities k ps).flatMap (whole a b) ++
      cities.flatMap fun x => cities.flatMap fun y =>
        (plans cities k ((y,b)::ps)).flatMap (links a x)
termination_by k _ => k

theorem mem_plans {cities : List V} (hall : ∀ x, x ∈ cities)
    (z : Weave ps qs rs j) {k : ℕ} (hk : qs.length + rs.length ≤ k) :
    (⟨qs,rs,j,z⟩ : Plan ps) ∈ plans cities k ps := by
  induction z generalizing k with
  | nil => simp [plans,zeroPlan]
  | left z ih | right z ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [plans]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,ih (k := k)
        (by simp only [List.length_cons] at hk; omega),by simp [whole]⟩)
  | @linkL ps qs rs a b x y e j adj z ih | @linkR ps qs rs a b x y e j adj z ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [plans]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hall _,List.mem_flatMap.mpr
        ⟨y,hall _,List.mem_flatMap.mpr ⟨_,ih (k := k) (by simp only [List.length_cons] at hk; omega),?_⟩⟩⟩)
      obtain ⟨s,t⟩ := e
      simp only [Adj,pairs] at adj
      rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [links] <;> first | exact .inl rfl | exact .inr rfl

def applyPlan (π : V → ℚ) (A : Finset V) (left right : Solver V) (p : Plan ps) : Answer ps :=
  splice p.ok (left (restrictTo π A) p.l) (right (restrictTo π Aᶜ) p.r)

end PCTSP.RoutingReduction
