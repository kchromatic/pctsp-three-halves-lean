module

public import Uniform.Frontier.Stream

@[expose] public section


/-!
Costed version of the raw WTAP parser. The parser needs no offsets,
bounds on the denominators, proof of feasibility or orientation as input.
It leaves any trailing bits intact, so it can also read a framed instance.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

abbrev Data := ℕ × ℕ × ℕ × List Ends × List Link
abbrev dataEnc := encProd encUnary (encProd encUnary
  (encProd encUnary (encProd (encList endsEnc) (encList linkEnc))))

def data (I : Input) : Data :=
  (I.n,I.e,I.l,List.ofFn (fun j => label (I.T j)),
    List.ofFn (fun j => (label (I.ends j),I.r j)))

def parse (x : Tape) : Data × Tape :=
  let n := Codec.count x
  let e := Codec.count (Codec.rest x)
  let l := Codec.links x
  let forest := many edge n e (Codec.rest (Codec.rest (Codec.rest x)))
  let ls := many link n l forest.2
  ((n,e,l,forest.1,ls.1),ls.2)

theorem parse_raw (I : Input) (x : Tape) : parse (I.raw ++ x) = (data I,x) := by
  have he := many_read edge I.n (fun j => Input.edge (I.T j))
    (fun j => label (I.T j)) (fun j => edge_read _)
  have hl := many_read link I.n
    (fun j => Input.edge (I.ends j) ++ field (I.r j).num.natAbs ++ field (I.r j).den)
    (fun j => (label (I.ends j),I.r j))
    (fun j => link_read _ _ (by have h : (0 : ℝ) ≤ I.r j := I.cut.1 j; exact_mod_cast h))
  simp only [List.append_assoc] at hl
  simp only [parse,Codec.links,Input.raw,List.append_assoc,Codec.count_unary,Codec.rest_unary,
    data,he,hl]

theorem parse_eq (I : Input) : parse I.raw = (data I,[]) := by
  simpa only [List.append_nil] using parse_raw I []

theorem parse_time : ComputableInPolyTime parse encBits (encProd dataEnc encBits) := by
  have x := (bits_encList_polyTime encBool).1
  have n := Codec.count_time.comp x
  have r := Codec.rest_time.comp x
  have e := Codec.count_time.comp r
  have l := Codec.links_time
  have tail := (bits_encList_polyTime encBool).2.comp
    (Codec.rest_time.comp (Codec.rest_time.comp r))
  have es := many_time edge_time edge_length n e tail
  have ls := many_time link_time link_length n l es.snd'
  exact (n.prod (e.prod (l.prod (es.fst'.prod ls.fst')))).prod ls.snd'

theorem labels_injective {n : ℕ} : Function.Injective (label (n := n)) := by
  intro a b h
  funext i
  cases i
  · exact Fin.ext (congrArg Prod.fst h)
  · exact Fin.ext (congrArg Prod.snd h)

theorem data_injective : Function.Injective data := by
  rintro ⟨n,e,l,T,ends,r,tree,cut⟩ ⟨n',e',l',T',ends',r',tree',cut'⟩ h
  simp only [data,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,hT,hL⟩ := h
  have t : T = T' := funext (fun j => labels_injective (congrFun (List.ofFn_injective hT) j))
  have a : ends = ends' := funext (fun j =>
    labels_injective (congrArg Prod.fst (congrFun (List.ofFn_injective hL) j)))
  have b : r = r' := funext (fun j => congrArg Prod.snd (congrFun (List.ofFn_injective hL) j))
  subst T' ends' r'
  rfl

theorem prefix_free {I J : Input} {x y : Tape} (h : I.raw ++ x = J.raw ++ y) :
    I = J ∧ x = y := by
  have eq := congrArg parse h
  rw [parse_raw,parse_raw,Prod.mk.injEq] at eq
  exact ⟨data_injective eq.1,eq.2⟩

def encoding : Input ↪ Tape :=
  ⟨Input.raw,fun _ _ h => (prefix_free (congrArg (fun x : Tape => x ++ []) h)).1⟩

theorem data_time : ComputableInPolyTime data encoding dataEnc := by
  have raw : ComputableInPolyTime Input.raw encoding encBits := .of_eq fun _ => rfl
  apply (parse_time.fst'.comp raw).of_enc_eq
  intro I
  simp only [Function.comp_apply,parse_eq]

#print axioms parse_raw
#print axioms parse_time
#print axioms data_time
end WTAP.Frontier.Raw
