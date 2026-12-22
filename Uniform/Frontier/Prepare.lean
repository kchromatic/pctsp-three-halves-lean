module

public import Uniform.Frontier.ApexTime
public import Uniform.Frontier.InputGrid

@[expose] public section


/-!
Preprocessing of the raw Cut instance. One bit computation produces the
rooted tables, births, link keys, both arm masks and the integer grid.
The interpretation uses the original TrimData definitions.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

abbrev Prepared := Layout × Profile × ℕ × List ℕ
abbrev preparedEnc := encProd layoutEnc (encProd profileEnc integralEnc)

def prepare (x : Tape) : Prepared :=
  let d := (parse x).1
  let y := layout d
  let ls := d.2.2.2.2.map Prod.fst
  (y,profile y.2.1 y.2.2.2.2 ls,integral y.2.2.2.1)

theorem prepare_time : ComputableInPolyTime prepare encBits preparedEnc := by
  have d := parse_time.fst'
  have y := layout_time.comp d
  have ls := (ComputableInPolyTime.map (fst endsEnc encRat)).comp d.snd'.snd'.snd'.snd'
  have t := y.snd'.fst'.prod y.snd'.snd'.snd'.snd'
  exact y.prod ((profile_time.comp (t.prod ls)).prod (integral_time.comp y.snd'.snd'.snd'.fst'))

noncomputable section

def height (I : Input) (l : Fin I.l) := (birth I l).val
def key (I : Input) := Root.number (height I)
def limbs (I : Input) (l : Fin I.l) := armPair (shores I) (label (I.ends l))

def trimData (I : Input) : TrimData (Fin I.l) (Fin I.e) where
  d := Root.scale I
  positive := Root.scale_pos I
  weight := Root.weight I
  key := key I
  onArm l j e := (armAt (limbs I l) j).getD e.val false

theorem profile_spec (I : Input) :
    profile (directed I) (shores I) (graph I.ends) =
      (List.ofFn (height I),List.ofFn (key I),List.ofFn (limbs I)) := by
  have h : (graph I.ends).map (apex (directed I) (shores I)) = List.ofFn (height I) := by
    rw [graph,List.map_ofFn]
    exact congrArg List.ofFn (funext (apex_spec I))
  simp only [profile,h,ranks_spec]
  rw [graph,List.map_ofFn]
  rfl

theorem prepare_spec (I : Input) :
    prepare I.raw =
      ((labels I,directed I,endpoints I,List.ofFn I.r,shores I),
       (List.ofFn (height I),List.ofFn (key I),List.ofFn (limbs I)),
       Root.scale I,List.ofFn (Root.weight I)) := by
  have he : (data I).2.2.2.2.map Prod.fst = graph I.ends := by
    rw [data,List.map_ofFn]
    rfl
  simp only [prepare,parse_eq,layout_spec,he,profile_spec,integral_spec]

theorem key_injective (I : Input) : Function.Injective (trimData I).key :=
  fun _ _ h => (Root.bijective (height I)).1 (Fin.ext h)

theorem key_ordered (I : Input) (l j : Fin I.l)
    (h : (trimData I).key l < (trimData I).key j) : birth I l ≤ birth I j :=
  le_of_not_gt (fun h' => h.not_ge
    (Root.number_mono (Or.inl h' : Root.before (height I) j l)).le)

theorem arm_union (I : Input) (l : Fin I.l) (e : Fin I.e) :
    ((trimData I).onArm l false e || (trimData I).onArm l true e) = true ↔
      e ∈ Undirected.path I.T I.ends l := by
  rw [← crosses_spec]
  simp only [trimData,limbs,armAt,armPair,shores,List.map_ofFn,tab_get,Function.comp_apply,
    Bool.false_eq_true,ite_false,ite_true,armBit,crosses,Prod.swap]
  have h (x y : Bool) : ((x && !y) || (y && !x)) = (x ^^ y) := by
    cases x <;> cases y <;> decide
  rw [h]

theorem trim_fits (I : Input) :
    (trimData I).Fits (Undirected.path I.T I.ends) (fun l => (I.r l : ℝ)) :=
  ⟨Root.weight_val I,arm_union I⟩

theorem trim_small (I : Input) : TrimData.Binary.Small (trimData I) (I.size+1) := by
  have hl := I.lower
  refine ⟨(grid_small I).1,fun l => ⟨(grid_small I).2 l,?_⟩⟩
  have h := (Root.number_lt (height I) l).trans_eq (Fintype.card_fin _)
  exact h.trans_le ((show I.l ≤ I.size+1 by omega).trans Nat.lt_two_pow_self.le)

#print axioms prepare_time
#print axioms prepare_spec
#print axioms trim_fits
#print axioms trim_small
end
end WTAP.Frontier.Raw
