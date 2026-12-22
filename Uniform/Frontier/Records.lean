module

public import Uniform.Frontier.DecodeTime
public import Uniform.Frontier.EncodeTime

@[expose] public section


/-!
Single-record readers for the raw Cut instance. Endpoints are binary,
with width inferred from the vertex count. Link coordinates consist of
two self-delimiting binary fields. Only the counts are stored in unary.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time Codec

abbrev Ends := ℕ × ℕ
abbrev Link := Ends × ℚ
abbrev Reader (α : Type) := ℕ → Tape → α × Tape

def label {n : ℕ} (a : Bool → Fin n) : Ends := ((a false).val,(a true).val)

def number (k : ℕ) (x : Tape) := (value (x.take k),x.drop k)
def integer (x : Tape) := number (count x) (rest x)

def edge : Reader Ends := fun n x =>
  let a := number (digits n) x
  let b := number (digits n) a.2
  ((a.1,b.1),b.2)

def link : Reader Link := fun n x =>
  let e := edge n x
  let a := integer e.2
  let b := integer a.2
  ((e.1,(a.1 : ℚ) / b.1),b.2)

theorem number_word {k n : ℕ} (x : Tape) (h : n < 2^k) :
    number k (word k n ++ x) = (n,x) := by
  have hw : (word k n).length = k := by simp [word]
  rw [number,List.take_left' hw,List.drop_left' hw,value_word h]

theorem integer_field (v : ℕ) (x : Tape) : integer (field v ++ x) = (v,x) := by
  rw [integer,field,List.append_assoc,count_unary,rest_unary,number_word (k := digits v) (n := v) x Nat.lt_log2_self]

theorem edge_read {n : ℕ} (e : Bool → Fin n) (x : Tape) :
    edge n (Input.edge e ++ x) = (label e,x) := by
  have bound : n < 2 ^ digits n := Nat.lt_log2_self
  simp only [edge,Input.edge,List.append_assoc,label,
    number_word _ ((e false).isLt.trans bound),number_word _ ((e true).isLt.trans bound)]

theorem link_read {n : ℕ} (e : Bool → Fin n) (q : ℚ) (hq : 0 ≤ q) (x : Tape) :
    link n ((Input.edge e ++ field q.num.natAbs ++ field q.den) ++ x) =
      ((label e,q),x) := by
  have hn : (q.num.natAbs : ℚ) = q.num := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  simp only [link,List.append_assoc,edge_read,integer_field,hn,Rat.num_div_den]

/-- Every residual stream is no longer than its input, on all bit strings. -/
def Shrinks {α : Type} (r : Reader α) :=
  ∀ n x, (r n x).2.length ≤ x.length

theorem number_length : Shrinks number := fun k x => by simp [number]

theorem integer_length (x : Tape) : (integer x).2.length ≤ x.length := by
  exact (number_length _ _).trans (by simp [rest])

theorem edge_length : Shrinks edge := by
  intro n x
  exact (number_length _ _).trans (number_length _ _)

theorem link_length : Shrinks link := by
  intro n x
  exact (integer_length _).trans ((integer_length _).trans (edge_length n x))

open Turing.MultiTapeTM ComputableInPolyTime

abbrev endsEnc := encProd encNat encNat
abbrev linkEnc := encProd endsEnc encRat
abbrev recordEnc := encProd encUnary encBits

def Costed {α : Type} (r : Reader α) (enc : α ↪ Tape) :=
  ComputableInPolyTime (fun z : ℕ × Tape => r z.1 z.2) recordEnc (encProd enc encBits)

theorem number_time : Costed number encNat := by
  have k := fst encUnary encBits
  have x := (bits_encList_polyTime encBool).1.comp (snd encUnary encBits)
  exact (value_time.comp ((takeUnary encBool).comp (x.prod k))).prod
    ((bits_encList_polyTime encBool).2.comp (listDropWithInput x k))

theorem integer_time : ComputableInPolyTime integer encBits (encProd encNat encBits) := by
  have x := (bits_encList_polyTime encBool).1
  have h := number_time
  unfold Costed at h
  exact h.comp ((count_time.comp x).prod ((bits_encList_polyTime encBool).2.comp (rest_time.comp x)))

theorem edge_time : Costed edge endsEnc := by
  have read := number_time
  unfold Costed at read
  have k := digits_time.comp (unary_to_binary.comp (fst encUnary encBits))
  have a := read.comp (k.prod (snd encUnary encBits))
  have b := read.comp (k.prod a.snd')
  exact (a.fst'.prod b.fst').prod b.snd'

theorem link_time : Costed link linkEnc := by
  have e := edge_time
  unfold Costed at e
  have a := integer_time.comp e.snd'
  have b := integer_time.comp a.snd'
  have q := rat_div.comp ((rat_natCast.comp a.fst').prod (rat_natCast.comp b.fst'))
  exact (e.fst'.prod q).prod b.snd'

#print axioms link_read
#print axioms link_time
end WTAP.Frontier.Raw
