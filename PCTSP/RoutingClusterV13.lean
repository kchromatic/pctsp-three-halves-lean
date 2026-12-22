module

public import PCTSP.RoutingCoverV13

@[expose] public section

/-! Grow a cluster until there is a bounded description of a separating region. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}

variable {δ : ℚ} {ps qs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}

theorem paths_perm (h : ps.Perm qs) (p : Paths (pairs V) ps W n) :
    Paths (pairs V) qs W n := by
  induction h generalizing W n with
  | nil => exact p
  | cons a _ ih =>
    cases p with
    | cons w tail => exact .cons w (ih tail)
  | swap a b l =>
    cases p with
    | cons w tail =>
      cases tail with
      | cons w' tail' =>
        rw [union_left_comm,add_left_comm]
        exact .cons w' (.cons w tail')
  | trans _ _ ih ih' => exact ih' (ih p)

theorem pick_walk (p : Paths (pairs V) ps W n) (hs : s ∈ W) :
    ∃ a b X u qs Y v, ps.Perm ((a,b)::qs) ∧ Walk (pairs V) a b X u ∧
      s ∈ X ∧ Paths (pairs V) qs Y v ∧ W = X ∪ Y ∧ n = u+v := by
  induction p with
  | nil => simp at hs
  | @cons a b X Y u v ps walk tail ih =>
    rcases mem_union.mp hs with hx|hy
    · exact ⟨a,b,X,u,ps,Y,v,.refl _,orient walk,hx,tail,rfl,rfl⟩
    obtain ⟨c,e,Z,w,rs,T,z,perm,hc,hz,pt,rfl,rfl⟩ := ih hy
    exact ⟨c,e,Z,w,(a,b)::rs,X∪T,u+z,
      (perm.cons _).trans (.swap _ _ _),hc,hz,.cons walk pt,union_left_comm _ _ _,add_left_comm _ _ _⟩

theorem bill_le_travel (hd : Split.Metric d) (A : Finset (V × V)) (m : V × V → ℕ) :
    bill d A m ≤ travel d m :=
  sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun _ _ _ => mul_nonneg (hd.nonneg _ _) (Nat.cast_nonneg _))

structure Cluster (d : V → V → ℚ) (δ : ℚ) (ps : List (V × V))
    (W : Finset V) (n : V × V → ℕ) : Prop where
  paths : Paths (pairs V) ps W n
  ne : ps ≠ []
  tour : ∃ s k, Walk (pairs V) s s W k ∧
    ∀ A, bill d A k ≤ 2 * bill d A n + 2 * (ps.length : ℚ) * δ

theorem single_cluster (hδ : 0 ≤ δ) (w : Walk (pairs V) s t W n) :
    Cluster d δ [(s,t)] W n := by
  refine ⟨by simpa using Paths.cons (Or.inl w) Paths.nil,by simp,s,n+n,?_,?_⟩
  · simpa using w.append (reverse_walk w)
  · intro A
    rw [bill_add]
    simp only [List.length_cons,List.length_nil,Nat.cast_succ,Nat.cast_zero]
    linarith

theorem Cluster.grow (hd : Split.Metric d) (c : Cluster d δ ps W n)
    (w : Walk (pairs V) s t Y v) {x y : V} (hx : x ∈ W) (hy : y ∈ Y)
    (hh : d y x ≤ δ) : Cluster d δ ((s,t)::ps) (Y ∪ W) (v+n) := by
  obtain ⟨a,k,hk,hb⟩ := c.tour
  have wx : Walk (pairs V) x y {x,y} (unitEdge (y,x)) := Walk.one (Or.inr ⟨rfl,rfl⟩)
  have cy : Walk (pairs V) y y Y (v+v) := by
    simpa using (w.append (reverse_walk w)).rotate (mem_union_left _ hy)
  have p := (((hk.rotate hx).append wx).append cy).append (reverse_walk wx)
  have he : W ∪ {x,y} ∪ Y ∪ {x,y} = Y ∪ W := by
    ext z
    simp only [mem_union,mem_insert,mem_singleton]
    by_cases h : z = x
    · subst z; simp [hx]
    by_cases h' : z = y
    · subst z; simp [hy]
    simp [h,h',or_comm]
  rw [he] at p
  refine ⟨.cons (Or.inl w) c.paths,by simp,x,_,p,?_⟩
  intro A
  have h := bill_le_travel hd A (unitEdge (y,x))
  rw [travel_unit] at h
  simp only [bill_add,List.length_cons,Nat.cast_succ]
  linarith [hb A]

theorem saturate {ps qs : List (V × V)} {W Y : Finset V} {n v : V × V → ℕ} (hd : Split.Metric d) (c : Cluster d δ ps W n)
    (tail : Paths (pairs V) qs Y v) :
    ∃ rs X u ts Z f, (ps ++ qs).Perm (rs ++ ts) ∧ Cluster d δ rs X u ∧
      Paths (pairs V) ts Z f ∧ W ∪ Y = X ∪ Z ∧ n+v = u+f ∧
      ∀ x ∈ X, ∀ y ∈ Z, δ < d y x := by
  by_cases h : ∀ x ∈ W, ∀ y ∈ Y, δ < d y x
  · exact ⟨ps,W,n,qs,Y,v,.refl _,c,tail,rfl,rfl,h⟩
  push Not at h
  obtain ⟨x,hx,y,hy,hh⟩ := h
  obtain ⟨s,t,B,w,ls,D,j,perm,hw,hb,hl,rfl,rfl⟩ := pick_walk tail hy
  obtain ⟨rs,X,u,ts,Z,f,pe,hc,pt,he,hf,hfar⟩ :=
    saturate hd (Cluster.grow hd c hw hx hb hh) hl
  refine ⟨rs,X,u,ts,Z,f,?_,hc,pt,?_,?_,hfar⟩
  · exact ((perm.append_left ps).trans (List.perm_middle)).trans pe
  · rw [← he,union_assoc,union_left_comm]
  · rw [← hf,add_assoc,add_left_comm]
termination_by qs.length
decreasing_by have := perm.length_eq; simp at this; omega

theorem cluster_split (hd : Split.Metric d) (hδ : 0 ≤ δ)
    (p : Paths (pairs V) ps W n) (hp : ps ≠ []) (h : ℕ)
    (hb : travel d n ≤ (h+1 : ℚ) * δ) :
    Cluster d δ ps W n ∨
    ∃ rs X u ts Z f C r, ps.Perm (rs ++ ts) ∧ Paths (pairs V) rs X u ∧
      Paths (pairs V) ts Z f ∧ W = X ∪ Z ∧ n = u+f ∧ rs ≠ [] ∧ ts ≠ [] ∧
      C.card ≤ ps.length * (h+2) ∧ X ⊆ region d C r ∧ Disjoint Z (region d C r) := by
  cases p with
  | nil => contradiction
  | @cons a b X Y u v ps walk tail =>
    obtain ⟨rs,B,w,ts,Z,f,pe,hc,pt,he,hf,hfar⟩ :=
      saturate hd (single_cluster hδ (orient walk)) tail
    change ((a,b)::ps).Perm (rs ++ ts) at pe
    by_cases ht : ts = []
    · subst ts
      cases pt
      simp only [union_empty,add_zero,List.append_nil] at he hf pe
      left
      rw [he,hf]
      obtain ⟨s,k,hk,hval⟩ := hc.tour
      exact ⟨paths_perm pe.symm hc.paths,hp,s,k,hk,by rw [pe.length_eq]; exact hval⟩
    right
    rw [hf,travel_add] at hb
    obtain ⟨s,k,hk,_⟩ := hc.tour
    obtain ⟨C,r,hsize,hr,hz⟩ := separator hd hδ hc.paths h
      (by linarith [travel_nn hd f]) ⟨s,hk.start⟩ hfar
    refine ⟨rs,B,w,ts,Z,f,C,r,pe,hc.paths,pt,he,hf,hc.ne,ht,?_,hr,hz⟩
    rw [pe.length_eq,List.length_append]
    exact hsize.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end PCTSP.RoutingReduction
