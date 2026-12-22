module

public import PCTSP.RoutingBasicV13

@[expose] public section

/-! A bounded list of instructions for splicing prescribed paths. Each
instruction consumes one demand on one side. A splice consumes a crossing
edge as well. Left and right solutions may visit arbitrary extra vertices. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}
variable {ps qs rs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}
variable {π : V → ℚ} {ρ δ : ℚ}
variable {j u m : V × V → ℕ} {a b x y : V} {e : V × V} {A X : Finset V}

inductive Weave : List (V × V) → List (V × V) → List (V × V) → (V × V → ℕ) → Type
  | nil : Weave [] [] [] 0
  | left {ps qs rs : List (V × V)} {a b : V} {j : V × V → ℕ} (p : Weave ps qs rs j) : Weave ((a,b)::ps) ((a,b)::qs) rs j
  | right {ps qs rs : List (V × V)} {a b : V} {j : V × V → ℕ} (p : Weave ps qs rs j) : Weave ((a,b)::ps) qs ((a,b)::rs) j
  | linkL {ps qs rs : List (V × V)} {a b x y : V} {e : V × V} {j : V × V → ℕ} (adj : Adj (pairs V) e x y) (p : Weave ((y,b)::ps) qs rs j) :
      Weave ((a,b)::ps) ((a,x)::qs) rs (unitEdge e + j)
  | linkR {ps qs rs : List (V × V)} {a b x y : V} {e : V × V} {j : V × V → ℕ} (adj : Adj (pairs V) e x y) (p : Weave ((y,b)::ps) qs rs j) :
      Weave ((a,b)::ps) qs ((a,x)::rs) (unitEdge e + j)

def Weave.flip {ps qs rs : List (V × V)} {j : V × V → ℕ} (z : Weave ps qs rs j) : Weave ps rs qs j :=
  match z with
  | .nil => .nil
  | .left z => .right z.flip
  | .right z => .left z.flip
  | .linkL adj z => .linkR adj z.flip
  | .linkR adj z => .linkL adj z.flip

theorem bridge (w : Walk (pairs V) a x X u) (adj : Adj (pairs V) e x y)
    (tail : Paths (pairs V) ((y,b)::ps) Y v) :
    Paths (pairs V) ((a,b)::ps) (X ∪ Y) (u + (unitEdge e + v)) := by
  cases tail with
  | @cons _ _ U T k f _ z r =>
    have h := orient z
    have wz := w.append (Walk.step adj h)
    rw [← union_assoc,← add_assoc (unitEdge e),← add_assoc u]
    have he : X ∪ insert x U = X ∪ U := by
      rw [union_insert,insert_eq_of_mem (mem_union_left _ w.finish)]
    rw [he] at wz
    exact .cons (Or.inl wz) r

theorem Weave.join (z : Weave ps qs rs j)
    (p : Paths (pairs V) qs X u) (q : Paths (pairs V) rs Y v) :
    Paths (pairs V) ps (X ∪ Y) (u+v+j) := by
  induction z generalizing X Y u v with
  | nil => cases p; cases q; simpa using (Paths.nil (g := pairs V))
  | left _ ih =>
    cases p with
    | cons w tail =>
      rw [union_assoc,add_assoc,add_assoc,← add_assoc _ v]
      exact .cons w (ih tail q)
  | right _ ih =>
    cases q with
    | cons w tail =>
      rw [union_left_comm,add_left_comm u,add_assoc]
      exact .cons w (ih p tail)
  | linkL adj _ ih =>
    cases p with
    | cons w tail =>
      convert bridge (orient w) adj (ih tail q) using 1
      · exact union_assoc _ _ _
      · ac_rfl
  | linkR adj _ ih =>
    cases q with
    | cons w tail =>
      convert bridge (orient w) adj (ih p tail) using 1
      · exact union_left_comm _ _ _
      · ac_rfl

open RuntimeOrdered (PartRoutes)

def stitch (x y : V) (mid : List V) (bs : Blocks V) :=
  (mid ++ (x::y::bs.headD [])) :: bs.tail

def Weave.run {ps qs rs : List (V × V)} {j : V × V → ℕ} (z : Weave ps qs rs j)
    (l r : Blocks V) : Blocks V :=
  match z with
  | .nil => []
  | .left z => l.headD [] :: z.run l.tail r
  | .right z => r.headD [] :: z.run l r.tail
  | @Weave.linkL _ _ _ _ _ _ _ x y _ _ _ z => stitch x y (l.headD []) (z.run l.tail r)
  | @Weave.linkR _ _ _ _ _ _ _ x y _ _ _ z => stitch x y (r.headD []) (z.run l r.tail)

theorem stitch_ok {mid : List V} {ys : Blocks V}
    (ht : Trace (pairs V) a x (a::mid) u) (adj : Adj (pairs V) e x y)
    (q : PartRoutes ((y,b)::ps) ys Y v) :
    PartRoutes ((a,b)::ps) (stitch x y mid ys)
      (visited (a::mid) x ∪ Y) (u+(unitEdge e+v)) := by
  cases q with
  | @cons _ _ bs _ _ W k m h tail =>
    have w := ht.append (Trace.cons (.move adj) h)
    have hh : visited (a::(mid ++ x::y::bs)) b =
        visited (a::mid) x ∪ visited (y::bs) b := by
      ext z; simp [visited]; tauto
    rw [← union_assoc,← hh,← add_assoc (unitEdge e),← add_assoc u]
    exact .cons w tail

theorem Weave.run_ok {l r : Blocks V} (z : Weave ps qs rs j)
    (p : PartRoutes qs l X u) (q : PartRoutes rs r Y v) :
    PartRoutes ps (z.run l r) (X ∪ Y) (u+v+j) := by
  induction z generalizing l r X Y u v with
  | nil => cases p; cases q; simp only [run,union_empty,add_zero]; exact .nil
  | left _ ih =>
    cases p with
    | cons w tail =>
      rw [union_assoc,add_assoc,add_assoc,← add_assoc _ v]
      exact .cons w (ih tail q)
  | right _ ih =>
    cases q with
    | cons w tail =>
      rw [union_left_comm,add_left_comm u,add_assoc]
      exact .cons w (ih p tail)
  | linkL adj _ ih =>
    cases p with
    | cons w tail =>
      rw [run,List.headD_cons,List.tail_cons]
      convert stitch_ok w adj (ih tail q) using 1
      · exact union_assoc _ _ _
      · ac_rfl
  | linkR adj _ ih =>
    cases q with
    | cons w tail =>
      rw [run,List.headD_cons,List.tail_cons]
      convert stitch_ok w adj (ih p tail) using 1
      · exact union_left_comm _ _ _
      · ac_rfl

def splice (z : Weave ps qs rs j) (l : Answer qs) (r : Answer rs) : Answer ps :=
  ⟨l.sites ∪ r.sites,l.used + r.used + j,z.run l.blocks r.blocks,z.run_ok l.tracks r.tracks⟩

theorem splice_le (hn : ∀ x, 0 ≤ π x) (A : Finset V) (z : Weave ps qs rs j)
    (l : Answer qs) (r : Answer rs) :
    score d π (splice z l r) ≤ score d (restrictTo π A) l +
      score d (restrictTo π Aᶜ) r + travel d j := by
  simp only [score,splice,travel_add]
  linarith [fee_split hn A l.sites r.sites]

def crossCount (A : Finset V) (m : V × V → ℕ) := ∑ e ∈ (pairs V).cut A, m e
def begins (A : Finset V) (ps : List (V × V)) :=
  (ps.map (fun p => if p.1 ∈ A then 1 else 0 : V × V → ℕ)).sum

theorem cross_add (A : Finset V) (u v : V × V → ℕ) :
    crossCount A (u+v) = crossCount A u + crossCount A v := by
  simp [crossCount,sum_add_distrib]

theorem cross_one (he : e ∈ (pairs V).cut A) : crossCount A (unitEdge e) = 1 := by
  simp [crossCount,unitEdge,he]

theorem begins_le (A : Finset V) (ps : List (V × V)) : begins A ps ≤ ps.length := by
  induction ps with
  | nil => simp [begins]
  | cons p ps ih =>
    unfold begins at *
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    split <;> omega

theorem begins_all (p : Paths (pairs V) ps W n) (hw : W ⊆ A) :
    begins A ps = ps.length := by
  induction p with
  | nil => simp [begins]
  | cons walk _ ih =>
    have h := hw (mem_union_left _ (orient walk).start)
    specialize ih (subset_union_right.trans hw)
    simp [begins,h] at ih ⊢
    omega


def Across (A : Finset V) (j : V × V → ℕ) := ∀ e, 0 < j e → e ∈ (pairs V).cut A

theorem across_step : Across A (unitEdge e + j) ↔ e ∈ (pairs V).cut A ∧ Across A j := by
  constructor
  · intro h
    exact ⟨h e (by simp [unitEdge]),fun f hf => h f (by simp only [Pi.add_apply]; omega)⟩
  · rintro ⟨he,hj⟩ f hf
    by_cases h : f = e
    · rwa [h]
    · exact hj _ (by simpa [unitEdge,h] using hf)

/-- Total number of demands after splitting. -/
theorem Weave.size (z : Weave ps qs rs j) (hj : Across A j) :
    qs.length + rs.length = ps.length + crossCount A j := by
  induction z with
  | nil => simp [crossCount]
  | left _ ih | right _ ih =>
    specialize ih hj
    simp only [List.length_cons]; omega
  | linkL adj _ ih | linkR adj _ ih =>
    obtain ⟨he,hj⟩ := across_step.mp hj
    specialize ih hj
    simp only [cross_add,cross_one he,List.length_cons] at *
    omega

theorem enter_bound (h : X ⊆ A) (he : e ∈ (pairs V).cut A)
    (adj : Adj (pairs V) e x y) :
    (if y ∈ X then 1 else 0) ≤ crossCount X (unitEdge e) := by
  split
  next hy =>
    have hy' := h hy
    suffices he' : e ∈ (pairs V).cut X by rw [cross_one he']
    simp only [Graph.cut,mem_filter,mem_univ,true_and] at he ⊢
    rcases adj with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] at he ⊢ <;>
      simp [hy'] at he <;> simp [hy,mt (@h x) he]
  · exact Nat.zero_le _

/-- At each smaller prefix, a new starting point consumes a former
crossing. The state width stays bounded after arbitrarily many splits. -/
theorem Weave.enter (z : Weave ps qs rs j) (hj : Across A j) (h : X ⊆ A) :
    begins X qs + begins X rs ≤ begins X ps + crossCount X j := by
  induction z with
  | nil => simp [begins]
  | left _ ih | right _ ih =>
    specialize ih hj
    simp only [begins,List.map_cons,List.sum_cons] at *
    omega
  | linkL adj _ ih | linkR adj _ ih =>
    obtain ⟨he,hj⟩ := across_step.mp hj
    have hh := enter_bound h he adj
    specialize ih hj
    simp only [begins,List.map_cons,List.sum_cons,cross_add] at *
    omega

end PCTSP.RoutingReduction
