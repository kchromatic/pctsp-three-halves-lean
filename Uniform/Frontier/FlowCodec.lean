module

public import Uniform.Frontier.FlowProgram

@[expose] public section

/-!
Serialize a labelled graph, a cut, and a flow history using arbitrary
vertex and edge enumerations. Edge scans use the enumeration order.
The residual predecessor and the reachable set commute with encoding.
-/
namespace WTAP.Frontier.Flow
open WTAP.Time WTAP.Local.Separation

variable {V K : Type} {n m : ℕ} (G : Graph V K) (w : K → ℕ)
    (v : V ≃ Fin n) (k : K ≃ Fin m)

def encode : Net :=
  (n,List.ofFn fun i => (((v (G.ends (k.symm i) false)).val,
    (v (G.ends (k.symm i) true)).val),w (k.symm i)))

def mask [DecidableEq V] (A : Finset V) := List.ofFn fun i => decide (v.symm i ∈ A)
def keys := List.ofFn k.symm
def arc (a : K × Bool) : Arc := ((k a.1).val,a.2)
def ledger (F : TCut.Flow.Trace K) : Ledger :=
  F.map fun b => (b.1,b.2.map (arc k))

def query (s t : V) : Query := (encode G w v k,(v s).val,(v t).val)
def search (s t : V) (F : TCut.Flow.Trace K) (d : ℕ) : Search :=
  (query G w v k s t,d,ledger k F)

theorem mem_keys (i : K) : i ∈ keys k := List.mem_ofFn.mpr (k.symm.surjective i)

@[simp] theorem encode_length : (encode G w v k).2.length = m := List.length_ofFn

theorem mask_get [DecidableEq V] (A : Finset V) (x : V) :
    (mask v A).getD (v x).val false = decide (x ∈ A) := by
  simp [mask]

theorem record_spec (i : K) :
    record (encode G w v k) (k i).val =
      (((v (G.ends i false)).val,(v (G.ends i true)).val),w i) := by
  simp [record,encode]

theorem endpoint_spec (a : K × Bool) :
    endpoint (encode G w v k) (arc k a) = (v (G.ends a.1 a.2)).val := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [endpoint,arc,record_spec]

theorem arcs_spec :
    arcs (encode G w v k) = (TCut.Flow.arcs (keys k)).map (arc k) := by
  have he : List.range m = (keys k).map (fun i => (k i).val) := by
    rw [keys,List.map_ofFn]
    simpa only [List.map_id] using Codec.tabulate (f := id)
      (g := (fun i => (k i).val) ∘ k.symm) (fun i => by simp)
  rw [arcs,encode_length,he,TCut.Flow.arcs,TCut.Flow.arcs,List.map_flatMap,List.flatMap_map]
  simp [arc]

private theorem max_bound (xs : List ℕ) (b : ℕ) :
    b ≤ xs.foldl max b ∧ ∀ x ∈ xs, x ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hl,hr⟩ := ih (max b y)
    refine ⟨(le_max_left _ _).trans hl,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | h
    · exact (le_max_right _ _).trans hl
    · exact hr x h

theorem width_spec (i : K) : w i ≤ 2 ^ width (encode G w v k) := by
  let xs := (encode G w v k).2.map Prod.snd
  have hi : w i ∈ xs := by
    simp [xs,encode,List.map_ofFn]
    exact ⟨k i,by simp⟩
  exact ((max_bound xs 0).2 _ hi).trans (Nat.size_le.mp (le_refl (xs.foldl max 0).size)).le

variable [DecidableEq K]

theorem delta_spec (d : ℕ) (P : List (K × Bool)) (i : K) :
    TCut.Flow.delta d (P.map (arc k)) (k i).val = TCut.Flow.delta d P i := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    simp [TCut.Flow.delta,arc,← Fin.ext_iff,ih]

theorem read_spec (F : TCut.Flow.Trace K) (i : K) :
    TCut.Flow.read (ledger k F) (k i).val = TCut.Flow.read F i := by
  induction F with
  | nil => rfl
  | cons b F ih =>
    change TCut.Flow.read ((b.1,b.2.map (arc k)) :: ledger k F) _ = _
    rw [TCut.Flow.read,TCut.Flow.read,delta_spec,ih]

variable [DecidableEq V] (s t : V) (F : TCut.Flow.Trace K) (d : ℕ)

theorem enters_spec (A : Finset V) (x : V) (a : K × Bool) :
    enters (search G w v k s t F d) (mask v A) (v x).val (arc k a) =
      TCut.Flow.enters G w (TCut.Flow.read F) d A x a := by
  have he : ((arc k a).1,!(arc k a).2) = arc k (a.1,!a.2) := rfl
  apply Bool.eq_iff_iff.mpr
  simp only [enters,search,query,TCut.Flow.enters,he,endpoint_spec,mask_get,
    Bool.and_eq_true,decide_eq_true_eq]
  simp [TCut.Flow.can,arc,read_spec,record_spec,← Fin.ext_iff,and_assoc]

theorem pred_spec (A : Finset V) (x : V) :
    pred? (search G w v k s t F d) (mask v A) (v x).val =
      (TCut.Flow.pred? G w (TCut.Flow.read F) d (keys k) A x).map (arc k) := by
  unfold pred? TCut.Flow.pred?
  rw [show (search G w v k s t F d).1.1 = encode G w v k from rfl,arcs_spec,List.find?_map]
  exact congrArg (fun p => ((TCut.Flow.arcs (keys k)).find? p).map (arc k))
    (funext (enters_spec G w v k s t F d A x))

variable [Fintype V]

theorem expand_spec (A : Finset V) :
    expand (search G w v k s t F d) (mask v A) =
      mask v (TCut.Flow.expand G w (TCut.Flow.read F) d (keys k) A) := by
  unfold expand mask
  apply Codec.tabulate
  intro i
  obtain ⟨x,rfl⟩ := v.surjective i
  change ((mask v A).getD (v x).val false ||
    (pred? (search G w v k s t F d) (mask v A) (v x).val).isSome) = _
  rw [mask_get,pred_spec]
  simp [TCut.Flow.expand]

theorem reach_spec (r : ℕ) :
    reach (search G w v k s t F d) r =
      mask v (TCut.Flow.reach G w (TCut.Flow.read F) d (keys k) s r) := by
  induction r with
  | zero =>
    rw [reach,Function.iterate_zero_apply,TCut.Flow.reach,mask]
    apply Codec.tabulate
    intro i
    obtain ⟨x,rfl⟩ := v.surjective i
    change decide ((v x).val = (v s).val) = _
    simp [← Fin.ext_iff]
  | succ r ih =>
    rw [reach,Function.iterate_succ_apply',← reach,ih,expand_spec]
    rfl

omit [DecidableEq K] in
theorem card_eq [Fintype K] (k : K ≃ Fin m) : Fintype.card K = m := by
  simpa using Fintype.card_congr k

theorem shore_spec :
    shore (search G w v k s t F d) =
      mask v (TCut.Flow.shore G w (TCut.Flow.read F) d (keys k) s) := by
  rw [shore,reach_spec,TCut.Flow.shore,card_eq v]
  rfl

#print axioms shore_spec
end WTAP.Frontier.Flow
