module

public import PCTSP.RoutingStarV13

@[expose] public section

/-! Remove a specified multiset of auxiliary traversals from a family,
without dropping any visited vertex or confusing parallel occurrences. -/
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
open Routing
variable {T H : Finset V} {P : Finset (Finset V)}

def Ends (I : Finset V) (ps : List (V × V)) :=
  ∀ p ∈ ps, p.1 ∈ I ∧ p.2 ∈ I

theorem sunder (w : Walk (pairs V) s t W n) (he : 0 < n e) :
    ∃ x y X Y u v, Adj (pairs V) e x y ∧
      Walk (pairs V) s x X u ∧ Walk (pairs V) y t Y v ∧
      W = X ∪ Y ∧ n = u+v+unitEdge e := by
  induction w with
  | stay a => simp at he
  | @step a b t f X v adj w ih =>
    by_cases h : e = f
    · subst f
      exact ⟨a,b,{a},X,0,v,adj,.stay a,w,by simp,by simp [add_comm]⟩
    obtain ⟨x,y,B,Y,u,j,ha,hx,hy,rfl,rfl⟩ := ih (by simpa [unitEdge,h] using he)
    exact ⟨x,y,insert a B,Y,unitEdge f+u,j,ha,.step adj hx,hy,by simp,by ac_rfl⟩

theorem remove_one (p : Paths (pairs V) ps W n) (hi : Ends I ps)
    (he : 0 < n e) (heu : e.1 ∈ I) (hev : e.2 ∈ I) :
    ∃ qs m, Paths (pairs V) qs W m ∧ Ends I qs ∧ qs.length = ps.length+1 ∧
      n = m + unitEdge e := by
  induction p with
  | nil => simp at he
  | @cons a b X Y u v ps walk tail ih =>
    have hab := hi (a,b) (by simp)
    have ht : Ends I ps := fun p hp => hi _ (List.mem_cons_of_mem _ hp)
    by_cases h : 0 < u e
    · obtain ⟨x,y,B,D,m,f,ha,wx,wy,rfl,rfl⟩ := sunder (orient walk) h
      have hxy : x ∈ I ∧ y ∈ I := by
        rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨heu,hev⟩
        · exact ⟨hev,heu⟩
      rw [union_assoc]
      refine ⟨(a,x)::(y,b)::ps,m+(f+v),.cons (Or.inl wx) (.cons (Or.inl wy) tail),
        ?_,by simp,by ac_rfl⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨hab.1,hxy.1⟩
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨hxy.2,hab.2⟩
      exact ht _ hq
    · simp only [Pi.add_apply] at he
      obtain ⟨qs,m,q,hq,hl,rfl⟩ := ih ht (by omega)
      refine ⟨(a,b)::qs,u+m,.cons walk q,?_,by simp [hl],by ac_rfl⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hab
      · exact hq _ hx

theorem remove_aux {ps : List (V × V)} {j : V × V → ℕ}
    (p : Paths (pairs V) ps W (n+j)) (hi : Ends I ps)
    (hj : ∀ e, 0 < j e → e.1 ∈ I ∧ e.2 ∈ I) :
    ∃ qs, Paths (pairs V) qs W n ∧ Ends I qs ∧ qs.length = ps.length + ∑ e, j e := by
  by_cases hz : j = 0
  · subst j
    exact ⟨ps,by simpa using p,hi,by simp⟩
  have hex : ∃ e, 0 < j e := by
    by_contra! h
    exact hz (funext fun e => Nat.eq_zero_of_le_zero (h e))
  obtain ⟨e,he⟩ := hex
  obtain ⟨ha,hb⟩ := hj _ he
  obtain ⟨qs,u,q,hq,hl,hu⟩ := remove_one p hi
    (e := e) (by simp only [Pi.add_apply]; omega) ha hb
  let f := fun x => j x - unitEdge e x
  have hf : j = f + unitEdge e := by
    funext x
    simp only [f,Pi.add_apply,unitEdge]
    split <;> first | subst x; omega | omega
  have heq : u = n + f := by
    rw [hf,← add_assoc] at hu
    exact (add_right_cancel hu).symm
  rw [heq] at q
  obtain ⟨rs,r,hr,hsize⟩ := remove_aux (j := f) q hq
    (fun x hx => hj x (lt_of_lt_of_le hx (Nat.sub_le _ _)))
  refine ⟨rs,r,hr,?_⟩
  rw [hf]
  simp only [Pi.add_apply,sum_add_distrib,unit_sum,mem_univ,ite_true]
  omega
termination_by ∑ e, j e
decreasing_by rw [hf]; simp [sum_add_distrib,unitEdge]

theorem Phi.initial (p : Phi I T P W n) (hne : I.Nonempty) (ht : T ⊆ I) :
    ∃ ps, Paths (pairs V) ps W n ∧ Ends I ps ∧ ps.length ≤ 1 + 3*I.card := by
  obtain ⟨s,hs⟩ := hne
  have w := p.euler_augmented hs ht
  have q : Paths (pairs V) [(s,s)] W (n+star s I T) := by
    simpa using Paths.cons (Or.inl w) Paths.nil
  obtain ⟨ps,hp,hi,hl⟩ := remove_aux q (by simp [Ends,hs]) (fun _ => star_support hs ht)
  exact ⟨ps,hp,hi,by rw [hl]; exact Nat.add_le_add_left (star_size s ht) _⟩

end PCTSP.RoutingReduction
