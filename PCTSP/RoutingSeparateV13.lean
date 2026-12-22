module

public import PCTSP.RoutingWeaveV13

@[expose] public section

/-! Any comparison family admits an exact splice at an arbitrary cut. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}
variable {ps qs rs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}
variable {π : V → ℚ} {ρ δ : ℚ}
variable {j u m : V × V → ℕ} {a b x y : V} {e : V × V} {A X : Finset V}

theorem cut_compl (A : Finset V) : (pairs V).cut Aᶜ = (pairs V).cut A := by
  ext e
  simp [Graph.cut,and_comm,or_comm]

theorem first_piece (w : Walk (pairs V) s t W n) (hs : s ∈ A) :
    W ⊆ A ∨ ∃ x y e X u Y v, Walk (pairs V) s x X u ∧ X ⊆ A ∧
      Adj (pairs V) e x y ∧ e ∈ (pairs V).cut A ∧ Walk (pairs V) y t Y v ∧
      W = X ∪ Y ∧ n = u + (unitEdge e + v) := by
  induction w with
  | stay a => exact Or.inl (singleton_subset_iff.mpr hs)
  | @step a b t e X n adj tail ih =>
    by_cases hb : b ∈ A
    · rcases ih hb with h|⟨x,y,f,U,u,Y,v,w,hu,hf,hc,w',rfl,rfl⟩
      · exact Or.inl (insert_subset hs h)
      exact Or.inr ⟨x,y,f,insert a U,unitEdge e + u,Y,v,.step adj w,insert_subset hs hu,
        hf,hc,w',by simp, (add_assoc _ _ _).symm⟩
    · right
      refine ⟨a,b,e,{a},0,X,n,.stay a,singleton_subset_iff.mpr hs,adj,?_,tail,by simp,by simp⟩
      rcases adj with ⟨h,h'⟩|⟨h,h'⟩ <;> simp [Graph.cut,h,h',hs,hb]

def Separated (A : Finset V) (ps : List (V × V)) (W : Finset V) (n : V × V → ℕ) :=
  ∃ qs rs X Y u v j, ∃ _ : Weave ps qs rs j, Across A j ∧
    Paths (pairs V) qs X u ∧ Paths (pairs V) rs Y v ∧
    X ⊆ A ∧ Disjoint Y A ∧ W = X ∪ Y ∧ n = u+v+j

theorem Separated.flip (z : Separated A ps W n) : Separated Aᶜ ps W n := by
  obtain ⟨qs,rs,X,Y,u,v,j,p,hj,hq,hr,hx,hy,rfl,rfl⟩ := z
  exact ⟨rs,qs,Y,X,v,u,j,p.flip,by simpa only [Across,cut_compl] using hj,hr,hq,
    fun x hh => mem_compl.mpr (disjoint_left.mp hy hh),
    disjoint_left.mpr fun x hh h => mem_compl.mp h (hx hh),union_comm _ _,by ac_rfl⟩

theorem Separated.add (z : Separated A ps W n) (w : Walk (pairs V) a b X u)
    (hx : X ⊆ A) : Separated A ((a,b)::ps) (X ∪ W) (u+n) := by
  obtain ⟨qs,rs,B,Y,i,v,j,p,hj,hq,hr,hb,hy,rfl,rfl⟩ := z
  exact ⟨(a,b)::qs,rs,X∪B,Y,u+i,v,j,.left p,hj,.cons (Or.inl w) hq,hr,
    union_subset hx hb,hy,(union_assoc _ _ _).symm,by ac_rfl⟩

theorem Separated.link (z : Separated A ((y,b)::ps) W n) (w : Walk (pairs V) a x X u)
    (hx : X ⊆ A) (adj : Adj (pairs V) e x y) (he : e ∈ (pairs V).cut A) :
    Separated A ((a,b)::ps) (X ∪ W) (u+(unitEdge e+n)) := by
  obtain ⟨qs,rs,B,Y,i,v,j,p,hj,hq,hr,hb,hy,rfl,rfl⟩ := z
  exact ⟨(a,x)::qs,rs,X∪B,Y,u+i,v,unitEdge e+j,.linkL adj p,across_step.mpr ⟨he,hj⟩,
    .cons (Or.inl w) hq,hr,union_subset hx hb,hy,(union_assoc _ _ _).symm,by ac_rfl⟩

theorem separate_walk {s t : V} {W : Finset V} {n : V × V → ℕ}
    (w : Walk (pairs V) s t W n) (z : Separated A ps Y v) :
    Separated A ((s,t)::ps) (W ∪ Y) (n+v) := by
  obtain ⟨B,hb,hs⟩ : ∃ B, (B = A ∨ B = Aᶜ) ∧ s ∈ B := by
    by_cases hs : s ∈ A
    · exact ⟨A,.inl rfl,hs⟩
    · exact ⟨Aᶜ,.inr rfl,mem_compl.mpr hs⟩
  have eq (qs : List (V × V)) (X : Finset V) (m : V × V → ℕ) :
      Separated B qs X m ↔ Separated A qs X m := by
    rcases hb with rfl|rfl
    · rfl
    · exact ⟨fun h => by simpa using h.flip,fun h => h.flip⟩
  rw [← eq]
  rcases first_piece w hs with h|⟨x,y,e,X,u,T,f,hx,ha,adj,he,ht,rfl,rfl⟩
  · exact ((eq _ _ _).mpr z).add w h
  have step := ((eq _ _ _).mpr (separate_walk ht z)).link hx ha adj he
  rw [union_assoc,add_assoc,add_assoc]
  exact step
termination_by ∑ e, n e
decreasing_by rw [show n = u + (unitEdge e + f) by assumption]; simp [sum_add_distrib,unitEdge]; omega

theorem separate (p : Paths (pairs V) ps W n) (A : Finset V) : Separated A ps W n := by
  induction p with
  | nil => exact ⟨[],[],∅,∅,0,0,0,.nil,by simp [Across],.nil,.nil,by simp,by simp,by simp,by simp⟩
  | cons w _ ih => exact separate_walk (orient w) ih

end PCTSP.RoutingReduction
