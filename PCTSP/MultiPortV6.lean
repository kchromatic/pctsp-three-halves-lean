module

public import PCTSP.Twins
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-! Multi-port star gadget for positive even degree caps.
Each capped vertex receives p(v) terminals with a nonterminal center.
The labels of original edges retain independent choices of both ports. -/
namespace PCTSP.MultiPortV6
open Finset Model
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

abbrev Vertex (p : V → ℕ) := Σ v : V, Option (Fin (p v))
abbrev Spoke (p : V → ℕ) := Σ v : V, Fin (p v)
abbrev Ext (g : Graph V E) (p : V → ℕ) :=
  Σ e : E, Fin (p (g.a e)) × Fin (p (g.b e))
abbrev Edge (g : Graph V E) (p : V → ℕ) := Ext g p ⊕ Spoke p

def center (p : V → ℕ) (v : V) : Vertex p := ⟨v,none⟩
def leaf (p : V → ℕ) (v : V) (i : Fin (p v)) : Vertex p := ⟨v,some i⟩
def port (p : V → ℕ) (R : Finset V) (v : V) (i : Fin (p v)) : Vertex p :=
  if v ∈ R then leaf p v i else center p v

def graph (g : Graph V E) (p : V → ℕ) (R : Finset V) : Graph (Vertex p) (Edge g p) where
  a := Sum.elim (fun t => port p R (g.a t.1) t.2.1) (fun s => leaf p s.1 s.2)
  b := Sum.elim (fun t => port p R (g.b t.1) t.2.2) (fun s => center p s.1)

private lemma mem_graph_cut (g : Graph V E) (p : V → ℕ) (R : Finset V)
    (S : Finset (Vertex p)) (e : Edge g p) :
    e ∈ (graph g p R).cut S ↔
      ((graph g p R).a e ∈ S ∧ (graph g p R).b e ∉ S) ∨
      ((graph g p R).b e ∈ S ∧ (graph g p R).a e ∉ S) :=
  Finset.mem_filter_univ _

def leaves (p : V → ℕ) (R : Finset V) : Finset (Vertex p) :=
  R.sigma fun v => (univ : Finset (Fin (p v))).image some

def terms (p : V → ℕ) (T R : Finset V) : Finset (Vertex p) :=
  T.image (center p) ∪ leaves p R

def split (g : Graph V E) (p : V → ℕ) (R : Finset V) (x : E → ℚ) : Edge g p → ℚ :=
  Sum.elim (fun t => if g.a t.1 = g.b t.1 then 0 else
    x t.1 / ((p (g.a t.1) : ℚ) * p (g.b t.1)))
    (fun s => if s.1 ∈ R then 1 - mass x (g.cut {s.1}) / p s.1 else 0)

def base (g : Graph V E) (p : V → ℕ) (c : E → ℚ) : Edge g p → ℚ :=
  Sum.elim (fun t => c t.1) (fun _ => 0)

def project (g : Graph V E) (p : V → ℕ) (y : Edge g p → ℚ) (e : E) : ℚ :=
  ∑ i : Fin (p (g.a e)), ∑ j : Fin (p (g.b e)), y (.inl ⟨e,(i,j)⟩)

def both (p : V → ℕ) (A : Finset V) : Finset (Vertex p) :=
  A.sigma fun _ => univ

def bottom (p : V → ℕ) (hp : ∀ v, 0 < p v) (R : Finset V) (S : Finset (Vertex p)) :=
  univ.filter (fun v => port p R v ⟨0,hp v⟩ ∈ S)

def intact (p : V → ℕ) (R : Finset V) (S : Finset (Vertex p)) : Prop :=
  ∀ v ∈ R, ∀ i j : Fin (p v), leaf p v i ∈ S ↔ leaf p v j ∈ S

variable {g : Graph V E} {p : V → ℕ} {R T : Finset V} {x c : E → ℚ}
    {S : Finset (Vertex p)}
    (hp : ∀ v, 0 < p v)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma center_injective : Function.Injective (center p) := fun _ _ h => congrArg Sigma.fst h

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma leaf_mem (v : V) (i : Fin (p v)) : leaf p v i ∈ leaves p R ↔ v ∈ R := by
  simp [leaf,leaves]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma center_not_leaf (v : V) : center p v ∉ leaves p R := by simp [center,leaves]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma both_mem (A : Finset V) (v : Vertex p) : v ∈ both p A ↔ v.1 ∈ A := by
  simp [both]

omit [Fintype E] [DecidableEq E] in
lemma port_bottom (h : intact p R S) (v : V) (i : Fin (p v)) :
    port p R v i ∈ S ↔ v ∈ bottom p hp R S := by
  unfold bottom
  simp only [mem_filter,mem_univ,true_and]
  by_cases hv : v ∈ R
  · simpa [port,hv] using h v hv i ⟨0,hp v⟩
  · simp [port,hv]

omit [Fintype E] [DecidableEq E] in
lemma intact_odd (hd : Disjoint T R) (hev : ∀ v ∈ R, Even (p v))
    (h : intact p R S) : oddCut (terms p T R) S ↔ oddCut T (bottom p hp R S) := by
  have hc : T.image (center p) ∩ S = (T ∩ bottom p hp R S).image (center p) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hm,hs⟩ := mem_inter.mp hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      have hv' : v ∉ R := fun hr => disjoint_left.mp hd hv hr
      exact mem_image.mpr ⟨v,mem_inter.mpr ⟨hv,(port_bottom hp h v ⟨0,hp v⟩).mp (by simpa [port,hv'] using hs)⟩,rfl⟩
    · intro hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      have hv' : v ∉ R := fun hr => disjoint_left.mp hd (mem_inter.mp hv).1 hr
      exact mem_inter.mpr ⟨mem_image.mpr ⟨v,(mem_inter.mp hv).1,rfl⟩,
        by simpa [port,hv'] using (port_bottom hp h v ⟨0,hp v⟩).mpr (mem_inter.mp hv).2⟩
  have hr : leaves p R ∩ S = leaves p (R ∩ bottom p hp R S) := by
    ext ⟨v,o⟩
    cases o with
    | none => simp [leaves]
    | some i =>
      change leaf p v i ∈ leaves p R ∩ S ↔ leaf p v i ∈ leaves p (R ∩ bottom p hp R S)
      simp only [mem_inter,leaf_mem]
      by_cases hv : v ∈ R
      · simpa [port,hv] using port_bottom hp h v i
      · simp [hv]
  have hdis : Disjoint (T.image (center p)) (leaves p R) := by
    apply disjoint_left.mpr
    intro z hz h'
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    exact center_not_leaf v h'
  have hcard : (leaves p (R ∩ bottom p hp R S)).card =
      ∑ v ∈ R ∩ bottom p hp R S, p v := by
    unfold leaves
    rw [card_sigma]
    apply sum_congr rfl
    intro v _
    rw [card_image_of_injective _ (Option.some_injective _),card_univ,Fintype.card_fin]
  have heven : Even ((leaves p (R ∩ bottom p hp R S)).card) := by
    rw [hcard]
    have aux (A : Finset V) (hA : A ⊆ R) : Even (∑ v ∈ A, p v) := by
      induction A using Finset.induction_on with
      | empty => simp
      | @insert v A hn ih =>
        rw [sum_insert hn]
        exact (hev v (hA (mem_insert_self _ _))).add (ih (subset_insert _ _ |>.trans hA))
    exact aux _ inter_subset_left
  unfold oddCut terms
  rw [union_inter_distrib_right,card_union_of_disjoint
    (hdis.mono inter_subset_left inter_subset_left),hc,hr,
    card_image_of_injective _ center_injective,Nat.odd_iff,Nat.odd_iff]
  rw [Nat.even_iff] at heven
  omega


omit [Fintype E] [DecidableEq E] in
include hp in
lemma odd_both (hd : Disjoint T R) (hev : ∀ v ∈ R, Even (p v)) (A : Finset V) :
    oddCut (terms p T R) (both p A) ↔ oddCut T A := by
  have hint : intact p R (both p A) := by
    intro v _ i j
    simp [both_mem,leaf]
  have hb : bottom p hp R (both p A) = A := by
    ext v
    simp only [bottom,mem_filter,mem_univ,true_and,both_mem]
    by_cases h : v ∈ R <;> simp [port,h,leaf,center]
  rw [intact_odd hp hd hev hint,hb]

omit [Fintype V] [DecidableEq E] in
include hp in
lemma split_nonneg (hx : ∀ e, 0 ≤ x e)
    (hb : ∀ v ∈ R, mass x (g.cut {v}) ≤ p v) :
    ∀ e, 0 ≤ split g p R x e := by
  rintro (t|s)
  · simp only [split,Sum.elim_inl]
    split <;> first | exact le_rfl | exact div_nonneg (hx _) (by positivity)
  · simp only [split,Sum.elim_inr]
    split
    · rename_i h
      rw [sub_nonneg,div_le_iff₀ (by exact_mod_cast hp s.1),one_mul]
      exact hb s.1 h
    · exact le_rfl

private def emass (g : Graph V E) (p : V → ℕ) (R : Finset V) (x : E → ℚ)
    (S : Finset (Vertex p)) (e : E) (i : Fin (p (g.a e))) (j : Fin (p (g.b e))) : ℚ :=
  if Sum.inl ⟨e,(i,j)⟩ ∈ (graph g p R).cut S then split g p R x (.inl ⟨e,(i,j)⟩) else 0

private def smass (g : Graph V E) (p : V → ℕ) (R : Finset V) (x : E → ℚ)
    (S : Finset (Vertex p)) (v : V) (i : Fin (p v)) : ℚ :=
  if Sum.inr ⟨v,i⟩ ∈ (graph g p R).cut S then split g p R x (.inr ⟨v,i⟩) else 0

private lemma decomp (g : Graph V E) (p : V → ℕ) (R : Finset V) (x : E → ℚ)
    (S : Finset (Vertex p)) :
    mass (split g p R x) ((graph g p R).cut S) =
      (∑ e, ∑ i, ∑ j, emass g p R x S e i j) + ∑ v, ∑ i, smass g p R x S v i := by
  have he (H : Finset (Edge g p)) : mass (split g p R x) H =
      ∑ t, if t ∈ H then split g p R x t else 0 := by
    simp [mass,← sum_filter]
  rw [he,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,emass,smass]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
include hp in
private lemma replicate (e : E) (d : ℚ) :
    (∑ _ : Fin (p (g.a e)), ∑ _ : Fin (p (g.b e)),
      d / ((p (g.a e) : ℚ) * p (g.b e))) = d := by
  have h1 : (p (g.a e) : ℚ) ≠ 0 := by exact_mod_cast (hp (g.a e)).ne'
  have h2 : (p (g.b e) : ℚ) ≠ 0 := by exact_mod_cast (hp (g.b e)).ne'
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp <;> ring

private lemma e_nonneg
    (hn : ∀ e, 0 ≤ split g p R x e) (S : Finset (Vertex p)) (e : E) (i j) :
    0 ≤ emass g p R x S e i j := by
  unfold emass
  split <;> first | apply hn | exact le_rfl

private lemma s_nonneg (hn : ∀ e, 0 ≤ split g p R x e) (v : V) (i) :
    0 ≤ smass g p R x S v i := by
  unfold smass
  split <;> first | apply hn | exact le_rfl

private lemma respect (h : intact p R S) :
    (∑ e, ∑ i, ∑ j, emass g p R x S e i j) = mass x (g.cut (bottom p hp R S)) := by
  unfold mass
  rw [Graph.cut,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases eq : g.a e = g.b e
  · simp [emass,split,eq]
  · have hh (i : Fin (p (g.a e))) (j : Fin (p (g.b e))) :
        Sum.inl ⟨e,(i,j)⟩ ∈ (graph g p R).cut S ↔
        (g.a e ∈ bottom p hp R S ∧ g.b e ∉ bottom p hp R S) ∨
        (g.b e ∈ bottom p hp R S ∧ g.a e ∉ bottom p hp R S) := by
      rw [mem_graph_cut]
      simp only [graph,Sum.elim_inl,port_bottom hp h]
    simp only [emass,hh,split,Sum.elim_inl,eq,ite_false]
    split
    · exact replicate hp e (x e)
    · simp


def separated (p : V → ℕ) (S : Finset (Vertex p)) (v : V) : Prop :=
  ∃ i j : Fin (p v), leaf p v i ∈ S ∧ leaf p v j ∉ S

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma not_intact (h : ¬ intact p R S) : ∃ v ∈ R, separated p S v := by
  classical
  by_contra hn
  apply h
  intro v hv i j
  constructor
  · intro hi
    by_contra hj
    exact hn ⟨v,hv,i,j,hi,hj⟩
  · intro hj
    by_contra hi
    exact hn ⟨v,hv,j,i,hj,hi⟩

private lemma spoke_lower {v : V} (hv : v ∈ R) (hs : separated p S v)
    (hn : ∀ e, 0 ≤ split g p R x e) :
    1 - mass x (g.cut {v}) / p v ≤ ∑ w, ∑ i, smass g p R x S w i := by
  obtain ⟨i,j,hi,hj⟩ := hs
  have he : ∃ k : Fin (p v), Sum.inr ⟨v,k⟩ ∈ (graph g p R).cut S := by
    by_cases h : center p v ∈ S
    · exact ⟨j,by rw [mem_graph_cut]; simp [graph,h,hj]⟩
    · exact ⟨i,by rw [mem_graph_cut]; simp [graph,h,hi]⟩
  obtain ⟨k,hk⟩ := he
  have hl : smass g p R x S v k = 1 - mass x (g.cut {v}) / p v := by
    simp [smass,hk,split,hv]
  rw [← hl]
  refine (single_le_sum (fun i _ => s_nonneg hn v i) (mem_univ k)).trans ?_
  exact single_le_sum (fun w _ => sum_nonneg fun i _ => s_nonneg hn w i) (mem_univ v)

include hp in
private lemma external_a_lower (e : E) (hv : g.a e ∈ R) (hsep : separated p S (g.a e))
    (hne : g.a e ≠ g.b e) (hn : ∀ e, 0 ≤ split g p R x e) :
    x e / p (g.a e) ≤ ∑ i, ∑ j, emass g p R x S e i j := by
  obtain ⟨i,k,hi,hk⟩ := hsep
  have hi' : port p R (g.a e) i ∈ S := by simpa [port,hv] using hi
  have hk' : port p R (g.a e) k ∉ S := by simpa [port,hv] using hk
  let d := x e / ((p (g.a e) : ℚ) * p (g.b e))
  have hl (j : Fin (p (g.b e))) : d ≤ ∑ i, emass g p R x S e i j := by
    have hex : ∃ l : Fin (p (g.a e)), Sum.inl ⟨e,(l,j)⟩ ∈ (graph g p R).cut S := by
      by_cases h : port p R (g.b e) j ∈ S
      · exact ⟨k,by rw [mem_graph_cut]; simp [graph,h,hk']⟩
      · exact ⟨i,by rw [mem_graph_cut]; simp [graph,h,hi']⟩
    obtain ⟨l,hl⟩ := hex
    have hx : emass g p R x S e l j = d := by simp [emass,hl,split,hne,d]
    rw [← hx]
    exact single_le_sum (fun k _ => e_nonneg hn S e k j) (mem_univ l)
  rw [sum_comm]
  have hsum := sum_le_sum (s := (univ : Finset (Fin (p (g.b e))))) (fun j _ => hl j)
  have heq : (∑ _ : Fin (p (g.b e)), d) = x e / p (g.a e) := by
    have h1 : (p (g.a e) : ℚ) ≠ 0 := by exact_mod_cast (hp (g.a e)).ne'
    have h2 : (p (g.b e) : ℚ) ≠ 0 := by exact_mod_cast (hp (g.b e)).ne'
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,d]
    field_simp <;> ring
  exact heq.symm.trans_le hsum

include hp in
private lemma external_b_lower (e : E) (hv : g.b e ∈ R) (hsep : separated p S (g.b e))
    (hne : g.a e ≠ g.b e) (hn : ∀ e, 0 ≤ split g p R x e) :
    x e / p (g.b e) ≤ ∑ i, ∑ j, emass g p R x S e i j := by
  obtain ⟨j,k,hj,hk⟩ := hsep
  have hj' : port p R (g.b e) j ∈ S := by simpa [port,hv] using hj
  have hk' : port p R (g.b e) k ∉ S := by simpa [port,hv] using hk
  let d := x e / ((p (g.a e) : ℚ) * p (g.b e))
  have hl (i : Fin (p (g.a e))) : d ≤ ∑ j, emass g p R x S e i j := by
    have hex : ∃ l : Fin (p (g.b e)), Sum.inl ⟨e,(i,l)⟩ ∈ (graph g p R).cut S := by
      by_cases h : port p R (g.a e) i ∈ S
      · exact ⟨k,by rw [mem_graph_cut]; simp [graph,h,hk']⟩
      · exact ⟨j,by rw [mem_graph_cut]; simp [graph,h,hj']⟩
    obtain ⟨l,hl⟩ := hex
    have hx : emass g p R x S e i l = d := by simp [emass,hl,split,hne,d]
    rw [← hx]
    exact single_le_sum (fun k _ => e_nonneg hn S e i k) (mem_univ l)
  have hsum := sum_le_sum (s := (univ : Finset (Fin (p (g.a e))))) (fun i _ => hl i)
  have heq : (∑ _ : Fin (p (g.a e)), d) = x e / p (g.b e) := by
    have h1 : (p (g.a e) : ℚ) ≠ 0 := by exact_mod_cast (hp (g.a e)).ne'
    have h2 : (p (g.b e) : ℚ) ≠ 0 := by exact_mod_cast (hp (g.b e)).ne'
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,d]
    field_simp <;> ring
  exact heq.symm.trans_le hsum

include hp in
private lemma incident_lower {v : V} (hv : v ∈ R) (hs : separated p S v)
    (hn : ∀ e, 0 ≤ split g p R x e) (e : E) (he : e ∈ g.cut {v}) :
    x e / p v ≤ ∑ i, ∑ j, emass g p R x S e i j := by
  simp only [Graph.cut,mem_filter,mem_univ,true_and,mem_singleton] at he
  rcases he with ⟨ha,hb⟩|⟨hb,ha⟩
  · have hs' : separated p S (g.a e) := by rw [ha]; exact hs
    have hn' : g.a e ≠ g.b e := fun h => hb (h.symm.trans ha)
    have h := external_a_lower hp e (ha.symm ▸ hv) hs' hn' hn
    exact (show x e / p v = x e / p (g.a e) by rw [ha]).trans_le h
  · have hs' : separated p S (g.b e) := by rw [hb]; exact hs
    have hn' : g.a e ≠ g.b e := fun h => ha (h.trans hb)
    have h := external_b_lower hp e (hb.symm ▸ hv) hs' hn' hn
    exact (show x e / p v = x e / p (g.b e) by rw [hb]).trans_le h

include hp in
theorem feasible (hx : EJ.Feas g T x)
    (hb : ∀ v ∈ R, mass x (g.cut {v}) ≤ p v) (hd : Disjoint T R)
    (hev : ∀ v ∈ R, Even (p v)) :
    EJ.Feas (graph g p R) (terms p T R) (split g p R x) := by
  have hn := split_nonneg hp hx.1 hb
  refine ⟨hn,?_⟩
  intro S hs
  rw [decomp]
  by_cases h : intact p R S
  · rw [respect hp h]
    exact le_add_of_le_of_nonneg (hx.2 _ ((intact_odd hp hd hev h).mp hs))
      (sum_nonneg fun v _ => sum_nonneg fun i _ => s_nonneg hn v i)
  · obtain ⟨v,hv,hsep⟩ := not_intact h
    have hl := spoke_lower hv hsep hn
    have he : mass x (g.cut {v}) / p v ≤ ∑ e, ∑ i, ∑ j, emass g p R x S e i j := by
      unfold mass
      rw [sum_div]
      refine (sum_le_sum (fun e he => incident_lower hp hv hsep hn e he)).trans ?_
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro e _ _
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => e_nonneg hn S e i j
    linarith only [he,hl]


omit [Fintype V] [Fintype E] [DecidableEq E] in
@[simp] lemma port_fst (v : V) (i : Fin (p v)) : (port p R v i).1 = v := by
  by_cases hv : v ∈ R <;> simp [port,hv,leaf,center]

include hp in
private lemma singleton_a (e : E) (hv : g.a e ∈ R) (hne : g.a e ≠ g.b e)
    (k : Fin (p (g.a e))) :
    (∑ i, ∑ j, emass g p R x {leaf p (g.a e) k} e i j) = x e / p (g.a e) := by
  have hn (j : Fin (p (g.b e))) : port p R (g.b e) j ≠ leaf p (g.a e) k := by
    intro h
    exact hne.symm (by simpa [leaf] using congrArg Sigma.fst h)
  have hc (i : Fin (p (g.a e))) (j : Fin (p (g.b e))) :
      (Sum.inl ⟨e,(i,j)⟩ : Edge g p) ∈ (graph g p R).cut {leaf p (g.a e) k} ↔ i = k := by
    simp only [Graph.cut,mem_filter,mem_univ,true_and,graph,Sum.elim_inl,mem_singleton,hn,not_false_eq_true,and_true,true_and,false_and,or_false,false_or]
    simp [port,hv,leaf]
  let d := x e / ((p (g.a e) : ℚ) * p (g.b e))
  have he (j : Fin (p (g.b e))) : (∑ i, emass g p R x {leaf p (g.a e) k} e i j) = d := by
    simp [emass,hc,split,hne,d]
  rw [sum_comm]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,d]
  have h1 : (p (g.a e) : ℚ) ≠ 0 := by exact_mod_cast (hp (g.a e)).ne'
  have h2 : (p (g.b e) : ℚ) ≠ 0 := by exact_mod_cast (hp (g.b e)).ne'
  field_simp <;> ring

include hp in
private lemma singleton_b (e : E) (hv : g.b e ∈ R) (hne : g.a e ≠ g.b e)
    (k : Fin (p (g.b e))) :
    (∑ i, ∑ j, emass g p R x {leaf p (g.b e) k} e i j) = x e / p (g.b e) := by
  have hn (i : Fin (p (g.a e))) : port p R (g.a e) i ≠ leaf p (g.b e) k := by
    intro h
    exact hne (by simpa [leaf] using congrArg Sigma.fst h)
  have hc (i : Fin (p (g.a e))) (j : Fin (p (g.b e))) :
      (Sum.inl ⟨e,(i,j)⟩ : Edge g p) ∈ (graph g p R).cut {leaf p (g.b e) k} ↔ j = k := by
    simp only [Graph.cut,mem_filter,mem_univ,true_and,graph,Sum.elim_inl,mem_singleton,hn,not_false_eq_true,and_true,true_and,false_and,or_false,false_or]
    simp [port,hv,leaf]
  let d := x e / ((p (g.a e) : ℚ) * p (g.b e))
  have he (i : Fin (p (g.a e))) : (∑ j, emass g p R x {leaf p (g.b e) k} e i j) = d := by
    simp [emass,hc,split,hne,d]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,d]
  have h1 : (p (g.a e) : ℚ) ≠ 0 := by exact_mod_cast (hp (g.a e)).ne'
  have h2 : (p (g.b e) : ℚ) ≠ 0 := by exact_mod_cast (hp (g.b e)).ne'
  field_simp <;> ring

include hp in
private lemma leaf_external (v : V) (hv : v ∈ R) (k : Fin (p v)) (e : E) :
    (∑ i, ∑ j, emass g p R x {leaf p v k} e i j) =
      if e ∈ g.cut {v} then x e / p v else 0 := by
  by_cases he : e ∈ g.cut {v}
  · rw [ite_eq_left he]
    simp only [Graph.cut,mem_filter,mem_univ,true_and,mem_singleton] at he
    rcases he with ⟨ha,hb⟩|⟨hb,ha⟩
    · subst v
      exact singleton_a hp e hv (fun h => hb h.symm) k
    · subst v
      exact singleton_b hp e hv ha k
  · rw [ite_eq_right he]
    by_cases hloop : g.a e = g.b e
    · simp [emass,split,hloop]
    · have ha : g.a e ≠ v := by
        intro h
        apply he
        have hh : g.b e ≠ v := fun hb => hloop (h.trans hb.symm)
        simp [Graph.cut,h,hh]
      have hb : g.b e ≠ v := by
        intro h
        apply he
        simp [Graph.cut,h,ha]
      have hna (i : Fin (p (g.a e))) : port p R (g.a e) i ≠ leaf p v k := by
        intro h
        exact ha (by simpa [leaf] using congrArg Sigma.fst h)
      have hnb (j : Fin (p (g.b e))) : port p R (g.b e) j ≠ leaf p v k := by
        intro h
        exact hb (by simpa [leaf] using congrArg Sigma.fst h)
      simp [emass,Graph.cut,graph,hna,hnb]

private lemma leaf_spoke (v : V) (hv : v ∈ R) (k : Fin (p v)) :
    (∑ w, ∑ i, smass g p R x {leaf p v k} w i) = 1 - mass x (g.cut {v}) / p v := by
  rw [sum_eq_single v]
  · have h (i : Fin (p v)) :
        smass g p R x {leaf p v k} v i =
          if i = k then 1 - mass x (g.cut {v}) / p v else 0 := by
      simp [smass,Graph.cut,graph,leaf,center,split,hv]
    simp [h]
  · intro w _ hw
    have hc : center p w ≠ leaf p v k := by
      intro h
      exact hw (congrArg Sigma.fst h)
    have hl (i : Fin (p w)) : leaf p w i ≠ leaf p v k := by
      intro h
      exact hw (congrArg Sigma.fst h)
    simp [smass,Graph.cut,graph,hc,hl]
  · simp

include hp in
theorem one (v : V) (hv : v ∈ R) (k : Fin (p v)) :
    mass (split g p R x) ((graph g p R).cut {leaf p v k}) = 1 := by
  have he : (∑ e, ∑ i, ∑ j, emass g p R x {leaf p v k} e i j) = mass x (g.cut {v}) / p v := by
    simp_rw [leaf_external hp v hv k]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,mass,sum_div]
  rw [decomp,he,leaf_spoke v hv k]
  ring

end PCTSP.MultiPortV6
