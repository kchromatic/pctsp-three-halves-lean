module

public import Uniform.Frontier.Parse
public import Uniform.Frontier.PathSpec

@[expose] public section


/-!
A bit vector records the vertices reached after an edge deletion.
A round scans all surviving undirected edges against the old vector.
The vector has constant width throughout. Vertex labels remain binary.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time

abbrev Edges := List Ends

def graph {n m : ℕ} (T : Fin m → Bool → Fin n) : Edges :=
  List.ofFn fun i => label (T i)

def touch (a : Tape) (v : ℕ) (p : Ends) :=
  (a.getD p.1 false && decide (p.2 = v)) ||
  (a.getD p.2 false && decide (p.1 = v))

def stepAt (es : Edges) (e : ℕ) (a : Tape) (v : ℕ) :=
  a.getD v false || (List.range es.length).any fun i =>
    !(decide (i = e)) && touch a v (es.getD i (0,0))

def expand (es : Edges) (e : ℕ) (a : Tape) :=
  (List.range a.length).map (stepAt es e a)

def start (n r : ℕ) := (List.range n).map fun i => decide (i = r)
def flood (es : Edges) (e n r : ℕ) := (expand es e)^[n] (start n r)

theorem expand_length (es : Edges) (e : ℕ) (a : Tape) : (expand es e a).length = a.length := by
  simp [expand]

variable {n m : ℕ} {a : Tape}

def Represents (a : Tape) (s : Finset (Fin n)) :=
  a.length = n ∧ ∀ v : Fin n, a.getD v.val false = true ↔ v ∈ s

theorem at_index {α : Type} {k : ℕ} (f : ℕ → α) (d : α) (i : ℕ) (hi : i < k) :
    ((List.range k).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getElem_range]

theorem start_spec (r : Fin n) : Represents (start n r.val) {r} := by
  refine ⟨by simp [start],?_⟩
  intro v
  rw [start,at_index _ _ _ v.isLt]
  simp [Fin.ext_iff]

theorem touch_spec {s : Finset (Fin n)} (h : Represents a s) (v : Fin n) (p : Bool → Fin n) :
    touch a v.val (label p) = true ↔ ∃ j : Bool, p j ∈ s ∧ p (!j) = v := by
  simp only [touch,label,Bool.or_eq_true,Bool.and_eq_true,h.2,Bool.exists_bool]
  have he (j : Bool) : decide ((p j).val = v.val) = true ↔ p j = v :=
    ⟨fun h => Fin.ext (of_decide_eq_true h),fun h => decide_eq_true (congrArg Fin.val h)⟩
  exact or_congr (and_congr Iff.rfl (he true)) (and_congr Iff.rfl (he false))

theorem graph_get (T : Fin m → Bool → Fin n) (i : Fin m) :
    (graph T).getD i.val (0,0) = label (T i) := by
  rw [graph,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

theorem stepAt_spec (T : Fin m → Bool → Fin n) (e : Fin m)
    {s : Finset (Fin n)} (h : Represents a s) (v : Fin n) :
    stepAt (graph T) e.val a v.val = true ↔ v ∈ Undirected.expand T e s := by
  have len : (graph T).length = m := List.length_ofFn
  simp only [stepAt,len,Bool.or_eq_true,h.2,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,Undirected.expand,
    Finset.mem_filter,Finset.mem_univ,true_and]
  apply or_congr_right
  constructor
  · rintro ⟨i,hi,ne,hv⟩
    let j : Fin m := ⟨i,hi⟩
    rw [show i = j.val from rfl,graph_get] at hv
    exact ⟨j,fun hj => ne (congrArg Fin.val hj),(touch_spec h v _).mp hv⟩
  · rintro ⟨j,ne,hv⟩
    refine ⟨j.val,j.isLt,fun he => ne (Fin.ext he),?_⟩
    rw [graph_get]
    exact (touch_spec h v _).mpr hv

theorem expand_spec (T : Fin m → Bool → Fin n) (e : Fin m)
    {s : Finset (Fin n)} (h : Represents a s) :
    Represents (expand (graph T) e.val a) (Undirected.expand T e s) := by
  refine ⟨(expand_length _ _ _).trans h.1,?_⟩
  intro v
  rw [expand,at_index _ _ _ (v.isLt.trans_eq h.1.symm)]
  exact stepAt_spec T e h v

theorem rounds (T : Fin m → Bool → Fin n) (e : Fin m) (r : Fin n) (k : ℕ) :
    Represents ((expand (graph T) e.val)^[k] (start n r.val)) (Undirected.reach T e r k) := by
  induction k with
  | zero => exact start_spec r
  | succ k ih =>
    rw [Function.iterate_succ_apply',Undirected.reach]
    exact expand_spec T e ih

theorem flood_spec (T : Fin m → Bool → Fin n) (e : Fin m) (r : Fin n) :
    Represents (flood (graph T) e.val n r.val)
      (Undirected.reach T e r (Fintype.card (Fin n))) := by
  rw [Fintype.card_fin]
  exact rounds T e r n

#print axioms flood_spec
end WTAP.Frontier.Raw
