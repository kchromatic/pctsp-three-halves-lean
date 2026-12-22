module

public import PCTSP.Dist
public import PCTSP.EJExtreme
public import PCTSP.EJTight

@[expose] public section

/-! A degree-two upper bound on designated nonterminals by splitting them
into pairs of artificial terminals. Labels include four copies of every
old edge; parallel copies at unsplit ends simplify the equal distribution. -/

namespace PCTSP.Twins
open Finset Model
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]

theorem twin_domination (g : Graph V E) (T : Finset V) [DecidableEq E] : JoinDomination g T :=
  EJ.dist_domination (EJ.edmonds_johnson (fun _ _ _ _ _ _ _ _ => EJ.extreme_step) V E g T)

abbrev Edge (V E : Type) := (E × Bool × Bool) ⊕ V

def port (R : Finset V) (v : V) (j : Bool) : V × Bool :=
  (v, if v ∈ R then j else false)

def graph (g : Graph V E) (R : Finset V) : Graph (V × Bool) (Edge V E) where
  a := Sum.elim (fun t => port R (g.a t.1) t.2.1) (fun v => (v,false))
  b := Sum.elim (fun t => port R (g.b t.1) t.2.2) (fun v => (v,true))

def terms (T R : Finset V) : Finset (V × Bool) :=
  T.image (fun v => (v,false)) ∪ (R ×ˢ univ)

def split (g : Graph V E) (R : Finset V) (x : E → ℚ) : Edge V E → ℚ :=
  Sum.elim (fun t => if g.a t.1 = g.b t.1 then 0 else x t.1 / 4)
    (fun v => if v ∈ R then 1 - mass x (g.cut {v}) / 2 else 0)

def bottom (S : Finset (V × Bool)) := univ.filter (fun v => (v,false) ∈ S)

def both (A : Finset V) : Finset (V × Bool) := A ×ˢ univ

def intact (R : Finset V) (S : Finset (V × Bool)) : Prop :=
  ∀ v ∈ R, (v,false) ∈ S ↔ (v,true) ∈ S

variable {g : Graph V E} {T R : Finset V} {x c : E → ℚ} {S : Finset (V × Bool)}

lemma intact_odd (hd : Disjoint T R) (h : intact R S) :
    oddCut (terms T R) S ↔ oddCut T (bottom S) := by
  let f := fun v : V => (v,false)
  have he : T.image f ∩ S = (T ∩ bottom S).image f := by
    ext ⟨v,j⟩
    cases j <;> simp [f,bottom]
  have h2 : (R ×ˢ (univ : Finset Bool)) ∩ S = (R ∩ bottom S) ×ˢ univ := by
    ext ⟨v,j⟩
    by_cases hv : v ∈ R
    · cases j <;> simp [hv,bottom,h v hv]
    · simp [hv]
  have h3 : Disjoint (T.image f) (R ×ˢ (univ : Finset Bool)) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact disjoint_left.mp hd hv (mem_product.mp hj).1
  unfold oddCut terms
  rw [union_inter_distrib_right,card_union_of_disjoint
    (h3.mono inter_subset_left inter_subset_left),he,h2,
    card_image_of_injective _ (show Function.Injective f from fun _ _ h' => congrArg Prod.fst h'),
    card_product,card_univ,Nat.odd_iff,Nat.odd_iff]
  simp

lemma odd_both (hd : Disjoint T R) (A : Finset V) :
    oddCut (terms T R) (both A) ↔ oddCut T A := by
  have ht : intact R (both A) := by simp [intact,both]
  rw [intact_odd hd ht]
  have hh : bottom (both A) = A := by ext; simp [bottom,both]
  rw [hh]

omit [Fintype V] in
lemma split_nonneg (hx : ∀ e, 0 ≤ x e)
    (hb : ∀ v ∈ R, mass x (g.cut {v}) ≤ 2) :
    ∀ e, 0 ≤ split g R x e := by
  rintro (e|v)
  · simp only [split,Sum.elim_inl]
    split <;> first | exact le_rfl | exact div_nonneg (hx _) (by norm_num)
  · simp only [split,Sum.elim_inr]
    split
    · rename_i h; linarith [hb v h]
    · exact le_rfl


end PCTSP.Twins
