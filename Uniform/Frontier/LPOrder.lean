module

public import Uniform.Frontier.CounterTime

@[expose] public section


/-!
Physical order of the complementary schedule LP. Budget rows precede
request rows. All four columns of a piece are consecutive, followed by
one slack column for each request. Request order is edge-major.
-/
namespace WTAP.Frontier.ScheduleData
open WTAP.Time Trimming Price

def choices : List Choice := [(false,false),(false,true),(true,false),(true,true)]

def addresses (x : Context) :=
  (List.range (edges x.1)).product (List.range (vertices x))

def both {α β : Type} (xs : List α) (ys : List β) := xs.map Sum.inl ++ ys.map Sum.inr

theorem enumerate_both {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) (mx : ∀ a, a ∈ xs) (my : ∀ b, b ∈ ys) :
    (both xs ys).Nodup ∧ ∀ z, z ∈ both xs ys := by
  constructor
  · rw [both,List.nodup_append]
    refine ⟨hx.map (fun _ _ => Sum.inl.inj),hy.map (fun _ _ => Sum.inr.inj),?_⟩
    rintro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp
  · rintro (a|b) <;> simp [both,mx,my]

noncomputable section
variable (I : Input)
abbrev Request := Fin I.e × Fin I.N
abbrev Constraint := Schedule.Row (Piece I) (Fin I.e) I.N
abbrev Column := Schedule.Col (Piece I) (Fin I.e) I.N

def point (p : Request I) := (p.1.val,p.2.val)
def requests := (List.finRange I.e).product (List.finRange I.N)
def pieces := List.ofFn (order I)
def rows : List (Constraint I) := both (pieces I) (requests I)
def columns : List (Column I) := both ((pieces I).product choices) (requests I)

theorem addresses_spec : addresses (context I.raw) = (requests I).map (point I) := by
  have eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
    rw [← List.ofFn_eq_map]
    simpa using (Codec.tabulate (n := n) (f := id) (g := Fin.val) (fun _ => rfl))
  have hed : edges (context I.raw).1 = I.e := edges_eq I
  rw [addresses,hed,vertices_spec,eq,eq,requests]
  simp only [List.product,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,point]

theorem pieces_spec : (context I.raw).2.2 = (pieces I).map (Trimming.entry I) := by
  rw [context,materialize_spec,pieces,List.map_ofFn]
  rfl

theorem requests_enum : (requests I).Nodup ∧ ∀ a, a ∈ requests I :=
  ⟨(List.nodup_finRange _).product (List.nodup_finRange _),
    fun _ => List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩⟩

theorem pieces_enum : (pieces I).Nodup ∧ ∀ p, p ∈ pieces I :=
  ⟨List.nodup_ofFn.mpr (order I).injective,fun p => List.mem_ofFn.mpr ((order I).surjective p)⟩

theorem rows_enum : (rows I).Nodup ∧ ∀ a, a ∈ rows I :=
  enumerate_both (pieces_enum I).1 (requests_enum I).1 (pieces_enum I).2 (requests_enum I).2

theorem columns_enum : (columns I).Nodup ∧ ∀ a, a ∈ columns I := by
  have all : ∀ c : Choice, c ∈ choices := by decide
  exact enumerate_both ((pieces_enum I).1.product (show choices.Nodup by decide))
    (requests_enum I).1 (fun a => List.mem_product.mpr ⟨(pieces_enum I).2 _,all _⟩)
    (requests_enum I).2

#print axioms addresses_spec
#print axioms rows_enum
#print axioms columns_enum
end
end WTAP.Frontier.ScheduleData
