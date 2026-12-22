module

public import Uniform.Frontier.Interface

@[expose] public section


/-!
The bit layout in Time.Encoding. A width, a denominator and a row count
are read from the tape. Row offsets depend only on those headers and the
number of links. Malformed strings have a total, unspecified interpretation.
-/
namespace WTAP.Frontier.Codec
open Time

abbrev Data := List Tape × List ℚ

def count (x : Tape) := x.idxOf false
def rest (x : Tape) := x.drop (count x + 1)
def value (x : Tape) := x.foldr Nat.bit 0

def readRows (l h k d : ℕ) (b : Tape) : Data :=
  let row := fun j => b.drop (j * (l + k))
  let keys := (List.range h).map fun j => (row j).take l
  let weights := (List.range h).map fun j =>
    (value (((row j).drop l).take k) : ℚ) / d
  (keys,weights)

def read (l : ℕ) (x : Tape) : Data :=
  let k := count x
  let d := value ((rest x).take k)
  let a := (rest x).drop k
  readRows l (count a) k d (rest a)

def numerator (d : ℕ) (q : ℚ) := ((d : ℚ) * q).num.natAbs

def write (d : ℕ) (t : Data) : Tape :=
  field d ++ unary t.1.length ++
    (List.range t.1.length).flatMap (fun j =>
      t.1.getD j [] ++ word (digits d) (numerator d (t.2.getD j 0)))

theorem count_unary (n : ℕ) (x : Tape) : count (unary n ++ x) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n+1) ++ x = true::(unary n ++ x) by simp [unary,List.replicate_succ]]
    simpa [count,List.idxOf_cons] using congrArg Nat.succ ih

theorem rest_unary (n : ℕ) (x : Tape) : rest (unary n ++ x) = x := by
  rw [rest,count_unary,List.drop_left' (by simp [unary])]

theorem value_word {k n : ℕ} (h : n < 2 ^ k) : value (word k n) = n := by
  induction k generalizing n with
  | zero => simp [word,show n = 0 by simpa using h,value]
  | succ k ih =>
    have step : word (k+1) n = n.testBit 0 :: word k (n/2) := by
      simp only [word,List.ofFn_succ,Fin.val_zero,Fin.val_succ,Nat.testBit_succ]
    rw [step,value,List.foldr_cons,← value,ih (by rw [pow_succ] at h; omega),
      Nat.bit_val,Nat.testBit_zero]
    by_cases hn : n % 2 = 1 <;> simp [hn] <;> omega

theorem tabulate {α : Type} {n : ℕ} {f : ℕ → α} {g : Fin n → α}
    (h : ∀ i, f i.val = g i) : (List.range n).map f = List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact h ⟨j,by simpa using hj⟩

theorem locate {n w : ℕ} (r : Fin n → Tape) (hw : ∀ i, (r i).length = w) (i : Fin n) :
    ∃ tail, (concat r).drop (i.val*w) = r i ++ tail := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have rows : concat r = r 0 ++ concat (fun j : Fin n => r j.succ) := by
      simp [concat,List.ofFn_succ]
    rw [rows]
    cases i using Fin.cases with
    | zero => exact ⟨concat (fun j : Fin n => r j.succ),by simp⟩
    | succ i =>
      rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm,← List.drop_drop,List.drop_left' (hw 0)]
      exact ih (fun j => r j.succ) (fun j => hw j.succ) i

theorem readRows_eq {l h k d : ℕ} (a : Fin h → Tape) (z : Fin h → ℕ)
    (ha : ∀ i, (a i).length = l) (hz : ∀ i, z i < 2^k) :
    readRows l h k d (concat fun i => a i ++ word k (z i)) =
      (List.ofFn a, List.ofFn fun i => (z i : ℚ) / d) := by
  let r := fun i => a i ++ word k (z i)
  have hw (i) : (r i).length = l+k := by simp [r,word,ha]
  refine Prod.ext (tabulate ?_) (tabulate ?_)
  · intro i
    obtain ⟨t,eq⟩ := locate r hw i
    change ((concat r).drop (i.val*(l+k))).take l = a i
    rw [eq,show r i = a i ++ word k (z i) from rfl,List.append_assoc,List.take_left' (ha i)]
  · intro i
    obtain ⟨t,eq⟩ := locate r hw i
    change (value ((((concat r).drop (i.val*(l+k))).drop l).take k) : ℚ) / d = _
    rw [eq,show r i = a i ++ word k (z i) from rfl,List.append_assoc,List.drop_left' (ha i),
      List.take_left' (by simp [word]),value_word (hz i)]

theorem read_eq {l h d : ℕ} (a : Fin h → Tape) (z : Fin h → ℕ)
    (ha : ∀ i, (a i).length = l) (hz : ∀ i, z i ≤ d) :
    read l (field d ++ unary h ++ concat fun i => a i ++ word (digits d) (z i)) =
      (List.ofFn a,List.ofFn fun i => (z i : ℚ) / d) := by
  have hw : (word (digits d) d).length = digits d := by simp [word]
  simp only [read,field,List.append_assoc,count_unary,rest_unary,List.take_left' hw,
    List.drop_left' hw,value_word (n := d) (k := digits d) Nat.lt_log2_self]
  exact readRows_eq a z ha (fun i => (hz i).trans_lt Nat.lt_log2_self)

theorem write_eq {d h : ℕ} {t : Data} (a : Fin h → Tape) (z : Fin h → ℕ)
    (hlen : t.1.length = h) (ha : ∀ i, t.1.getD i.val [] = a i)
    (hz : ∀ i, numerator d (t.2.getD i.val 0) = z i) :
    write d t = field d ++ unary h ++ concat fun i => a i ++ word (digits d) (z i) := by
  have rows : (List.range h).map (fun j =>
      t.1.getD j [] ++ word (digits d) (numerator d (t.2.getD j 0))) =
      List.ofFn (fun i => a i ++ word (digits d) (z i)) :=
    tabulate (fun i => by rw [ha i,hz i])
  rw [write,hlen,List.flatMap_def,rows,concat]

#print axioms read_eq
end WTAP.Frontier.Codec
