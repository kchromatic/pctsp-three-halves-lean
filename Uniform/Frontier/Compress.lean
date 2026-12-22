module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
public import Uniform.Frontier.Grid

@[expose] public section


/-!
Compression of an explicit distribution with d Boolean statistics.
Each outcome has a bit string. Its first d bits are the statistics
(zero-padded), and further bits can carry an arbitrary payload.
A constant row preserves total mass. The machine selects all successive
matrices and pivots from its current table.
-/
namespace WTAP.Frontier.Compress
open Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime

abbrev Key := List Bool
abbrev Table := List Key × List ℚ
abbrev keyEnc := encList encBool
abbrev keysEnc := encList keyEnc
abbrev wEnc := encList encRat
abbrev tableEnc := encProd keysEnc wEnc
abbrev inputEnc := encProd encUnary tableEnc

def bit (i : ℕ) (k : Key) : ℚ := if k.getD i false then 1 else 0
def matrix (d : ℕ) (keys : List Key) : RatTable :=
  ⟨d+1,keys.length,keys.map (fun _ => 1) :: (List.range d).map
    (fun i => keys.map (bit i))⟩

def update (d : ℕ) (t : Table) : Table :=
  let v := pivot (matrix d t.1,t.2)
  (v.map (fun z => t.1.getD z.1 []),v.map Prod.snd)

def step (d : ℕ) (t : Table) := if d+1 < t.1.length then update d t else t

def compress (d : ℕ) (t : Table) := (step d)^[t.1.length] t

theorem bit_time : ComputableInPolyTime (fun x : ℕ × Key => bit x.1 x.2)
    (encProd encUnary keyEnc) encRat := by
  have h := (listGetD (encA := encBool) (encL := keyEnc) false).comp
    ((snd encUnary keyEnc).prod (fst encUnary keyEnc))
  exact h.ite (const 1) (const 0)

theorem matrix_time : ComputableInPolyTime (fun x : ℕ × List Key => matrix x.1 x.2)
    (encProd encUnary keysEnc) RatTable.enc := by
  have d := fst encUnary keysEnc
  have ks := snd encUnary keysEnc
  have row : ComputableInPolyTime (fun p : (ℕ × List Key) × ℕ => p.1.2.map (bit p.2))
      (encProd (encProd encUnary keysEnc) encUnary) wEnc :=
    mapWith (f := fun z : ℕ × Key => bit z.1 z.2) bit_time (snd _ _) (fst _ _).snd'
  have rows := mapWithInput (f := fun x : ℕ × List Key => fun i => x.2.map (bit i))
    (range.comp d) row
  have ones : ComputableInPolyTime (fun x : ℕ × List Key => x.2.map (fun _ => (1:ℚ)))
      (encProd encUnary keysEnc) wEnc := (map (const 1)).comp ks
  have mat := (unary_succ.comp d).prod (((length_list keyEnc).comp ks).prod ((cons wEnc).comp (ones.prod rows)))
  exact mat.of_enc_eq fun _ => rfl

theorem update_time : ComputableInPolyTime (fun x : ℕ × Table => update x.1 x.2)
    inputEnc tableEnc := by
  have ks := (snd encUnary tableEnc).fst'
  have m := matrix_time.comp ((fst encUnary tableEnc).prod ks)
  have v := pivot_time.comp (m.prod (snd encUnary tableEnc).snd')
  have selectKey : ComputableInPolyTime
      (fun p : List Key × (ℕ × ℚ) => p.1.getD p.2.1 [])
      (encProd keysEnc (encProd encUnary encRat)) keyEnc :=
    (listGetD (encA := keyEnc) (encL := keysEnc) []).comp
      ((fst _ _).prod (snd _ _).fst')
  exact (mapWith (f := fun p : List Key × (ℕ × ℚ) => p.1.getD p.2.1 [])
    selectKey ks v).prod ((map (snd encUnary encRat)).comp v)

theorem step_time : ComputableInPolyTime (fun x : ℕ × Table => step x.1 x.2)
    inputEnc tableEnc := by
  have t := snd encUnary tableEnc
  have lt := unary_lt.comp ((unary_succ.comp (fst encUnary tableEnc)).prod
    ((length_list keyEnc).comp t.fst'))
  apply (lt.ite update_time t).of_enc_eq
  intro x
  simp [step]

#print axioms step_time
theorem constant_entry (d : ℕ) (ks : List Key) (j : ℕ) (hj : j < ks.length) :
    (matrix d ks).entry 0 j = 1 := by
  simp [Cslib.RowTable.entry,matrix,hj]

theorem constant (d : ℕ) (ks : List Key) : ∃ r, ∀ j, (matrix d ks).toMatrix r j = 1 :=
  ⟨⟨0,Nat.succ_pos d⟩,fun j => constant_entry d ks j.val j.isLt⟩

theorem bit_entry (d : ℕ) (ks : List Key) {i j : ℕ} (hi : i < d) (hj : j < ks.length) :
    (matrix d ks).entry (i+1) j = bit i (ks.getD j []) := by
  simp [Cslib.RowTable.entry,matrix,hj,hi]

def budget (d n : ℕ) := 2*(d+1)+1 + (2*n+1 + (d+1)*(2*(n*(2*6+1))+1))

theorem matrix_size (d : ℕ) (ks : List Key) {n : ℕ} (h : ks.length ≤ n) :
    (RatTable.enc (matrix d ks)).length ≤ budget d n := by
  have wf : (matrix d ks).WellFormed := by
    refine ⟨by simp [matrix],?_⟩
    intro row hr
    rcases List.mem_cons.mp hr with rfl|hr
    · simp [matrix]
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
    simp [matrix]
  have small : ∀ i < (matrix d ks).numRows, ∀ j < (matrix d ks).numCols,
      (encRat ((matrix d ks).entry i j)).length ≤ 6 := by
    intro i hi j hj
    cases i with
    | zero => rw [constant_entry _ _ _ hj,length_encRat]; decide
    | succ i =>
      rw [bit_entry _ _ (Nat.lt_of_succ_lt_succ hi) hj]
      unfold bit
      split <;> rw [length_encRat] <;> decide
  refine (RatTable.length_enc_le wf small).trans ?_
  change budget d ks.length ≤ budget d n
  unfold budget
  gcongr

structure Valid (t : Table) : Prop where
  dim : t.2.length = t.1.length
  mass : t.2.sum = 1
  pos : ∀ q ∈ t.2, 0 < q

theorem Valid.prob {t : Table} (h : Valid t) : Prob t.2 :=
  ⟨h.mass,fun q hq => (h.pos q hq).le⟩

theorem Valid.entries {t : Table} (h : Valid t) (d : ℕ) :
    ∀ i, 0 < weights (matrix d t.1) t.2 i := by
  intro i
  have hi : i.val < t.2.length := h.dim.symm ▸ i.isLt
  rw [weights,List.getD_eq_getElem _ _ hi]
  exact h.pos _ (List.getElem_mem _)

theorem advance (d : ℕ) (t : Table) (ht : Valid t) (wide : d+1 < t.1.length) :
    Valid (update d t) ∧ (update d t).1 ⊆ t.1 ∧ (update d t).1.length < t.1.length := by
  let M := matrix d t.1
  have dim : t.2.length = M.numCols := ht.dim
  obtain ⟨drop,_,_,_,_,hs⟩ := pivot_spec M wide (constant _ _) t.2 dim (ht.entries d)
  refine ⟨⟨by simp [update],(totals M wide (constant _ _) t.2 dim (ht.entries d)).trans ht.mass,
    ?_⟩,?_,?_⟩
  · intro q hq
    obtain ⟨⟨i,a⟩,hm,rfl⟩ := List.mem_map.mp hq
    exact (hs i a).mp hm |>.choose_spec.2
  · intro k hk
    obtain ⟨⟨i,q⟩,hm,rfl⟩ := List.mem_map.mp hk
    obtain ⟨hi,_⟩ := (hs i q).mp hm
    change t.1.getD i [] ∈ t.1
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  · rw [update,List.length_map]
    exact drop.trans_eq ht.dim

structure Reach (d : ℕ) (u : Table) (i : ℕ) (t : Table) : Prop where
  valid : Valid t
  keys : t.1 ⊆ u.1
  progress : t.1.length ≤ d+1 ∨ t.1.length + i ≤ u.1.length
  chain : ∃ n, Chain (budget d u.1.length) u.2 n t.2

theorem Reach.len {d i : ℕ} {u t : Table} (h : Reach d u i t) (hu : Valid u) :
    t.1.length ≤ u.1.length := by
  obtain ⟨_,ch⟩ := h.chain
  rw [← h.valid.dim,← hu.dim]
  exact (Nat.le_add_right _ _).trans ch.length

theorem run (d : ℕ) (u : Table) (hu : Valid u) (i : ℕ) :
    Reach d u i ((step d)^[i] u) := by
  induction i with
  | zero => exact ⟨hu,fun _ h => h,.inr le_rfl,0,.initial⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let t := (step d)^[i] u
    change Reach d u (i+1) (step d t)
    unfold step
    split
    next wide =>
      obtain ⟨v,ks,lt⟩ := advance d t ih.valid wide
      refine ⟨v,fun _ h => ih.keys (ks h),.inr ?_,?_⟩
      · have prog : t.1.length ≤ d+1 ∨ t.1.length + i ≤ u.1.length := ih.progress
        omega
      · obtain ⟨n,h⟩ := ih.chain
        exact ⟨n+1,h.step (matrix d t.1) (matrix_size _ _ (ih.len hu)) wide
          (constant _ _) ih.valid.dim (ih.valid.entries d)⟩
    next hw => exact ⟨ih.valid,ih.keys,.inl (le_of_not_gt hw),ih.chain⟩

theorem small (d : ℕ) (t : Table) (h : Valid t) :
    (compress d t).1.length ≤ d+1 := by
  have prog := (run d t h t.1.length).progress
  unfold compress
  omega

/-- Only the bits of the dimension and table are presented to the machine. -/
abbrev Input := {x : ℕ × Table // Valid x.2}
def enc : Input ↪ List Bool := ⟨fun x => inputEnc x.val,fun _ _ h =>
  Subtype.ext (inputEnc.injective h)⟩

def bound (c e : ℕ) (p : Input) :=
  let n := p.val.2.1.length
  let d := p.val.1
  let L := (keysEnc p.val.2.1).length
  let w := bits p.val.2.2
  2 * (n * (2 * L + 1)) + 1 +
    n * (2 * (3*(w + n * (c * (budget d n + 1)^e) + 1)+3) + 1)

theorem read_input : ComputableInPolyTime (fun x : Input => x.val) enc inputEnc :=
  .of_eq fun _ => rfl

theorem bound_poly (c e : ℕ) : PolyBounded (fun p => (enc p).length) (bound c e) := by
  have hd : PolyBounded (fun p => (enc p).length) (fun p => p.val.1) := by
    simpa only [encUnary_apply,List.length_replicate] using read_input.fst'.polyBounded_length
  have hn : PolyBounded (fun p => (enc p).length) (fun p => p.val.2.1.length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using
      ((length_list keyEnc).comp read_input.snd'.fst').polyBounded_length
  have hk := read_input.snd'.fst'.polyBounded_length
  have hw := read_input.snd'.snd'.polyBounded_length
  unfold bound bits budget
  growth_poly

theorem compress_time : ComputableInPolyTime
    (fun p : Input => compress p.val.1 p.val.2) enc tableEnc := by
  obtain ⟨c,e,hs⟩ := storage_bound
  refine iterateWith (step := step) read_input.fst'
    ((length_list keyEnc).comp read_input.snd'.fst') read_input.snd'
    step_time (bound_poly c e) ?_
  intro p i _
  let u := p.val.2
  let t := (step p.val.1)^[i] u
  have h : Reach p.val.1 u i t := run _ _ p.property _
  obtain ⟨_,ch⟩ := h.chain
  have hw := hs p.property.prob ch
  rw [p.property.dim] at hw
  have hk : (keysEnc t.1).length ≤ u.1.length * (2 * (keysEnc u.1).length + 1) := by
    refine (length_encList_le keyEnc t.1 (b := (keysEnc u.1).length) ?_).trans
      (Nat.mul_le_mul_right _ (h.len p.property))
    exact fun k hm => SizedListEncoding.length_elem_le (encA := keyEnc)
      (encL := keysEnc) _ _ (h.keys hm)
  change (encProd keysEnc wEnc t).length ≤ bound c e p
  rw [length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _) hw

#print axioms compress_time

/-- The expected value of a specified bit of an outcome. -/
def marginal (i : ℕ) (t : Table) :=
  ((List.range t.2.length).map fun j => bit i (t.1.getD j []) * t.2.getD j 0).sum

theorem row_sum (d i : ℕ) (hi : i < d) (ks : List Key) (w : List ℚ)
    (h : w.length = ks.length) :
    (matrix d ks).toMatrix.mulVec (weights (matrix d ks) w) ⟨i+1,Nat.succ_lt_succ hi⟩ =
      marginal i (ks,w) := by
  rw [Matrix.mulVec,dotProduct,← List.sum_ofFn,marginal]
  congr 1
  apply List.ext_getElem
  · simp [matrix,h]
  · intro j hj _
    have hj' : j < ks.length := by simpa only [List.length_ofFn,matrix] using hj
    rw [List.getElem_ofFn,List.getElem_map,List.getElem_range,Cslib.RowTable.toMatrix_apply]
    exact congrArg (fun q => q * w.getD j 0) (bit_entry d ks hi hj')

private theorem reindex (i : ℕ) (ks : List Key) (v : List (ℕ × ℚ)) :
    marginal i (v.map (fun z => ks.getD z.1 []),v.map Prod.snd) =
      (v.map (fun z => bit i (ks.getD z.1 []) * z.2)).sum := by
  unfold marginal
  congr 1
  apply List.ext_getElem
  · simp
  · intro j _ hj
    have h : j < v.length := by simpa using hj
    simp [h]

private theorem omit_zero (f : ℕ → ℚ) (v : List (ℕ × ℚ)) (hn : ∀ z ∈ v, 0 ≤ z.2) :
    ((v.filter fun z => decide (0 < z.2)).map (fun z => f z.1 * z.2)).sum =
      (v.map (fun z => f z.1 * z.2)).sum := by
  induction v with
  | nil => simp
  | cons z v ih =>
    have ht := ih (fun a ha => hn a (by simp [ha]))
    rcases (hn z (by simp)).eq_or_lt with h|h
    · simp [← h,ht]
    · simp [h,ht]

theorem update_marginal (d i : ℕ) (hi : i < d) (t : Table) (ht : Valid t)
    (wide : d+1 < t.1.length) : marginal i (update d t) = marginal i t := by
  let M := matrix d t.1
  let w := shifted (M,t.2)
  have size : w.length = t.1.length := (shifted_length _).trans ht.dim
  obtain ⟨hn,_,hp⟩ := shifted_spec M wide (constant _ _) t.2 ht.dim (ht.entries d)
  let v := (List.range w.length).map fun j => (j,w.getD j 0)
  have hz : ∀ z ∈ v, 0 ≤ z.2 := by
    intro z h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact hn ⟨j,(List.mem_range.mp hj).trans_eq size⟩
  have he : marginal i (t.1,w) = marginal i t := by
    rw [← row_sum d i hi t.1 w size]
    exact (congrFun hp ⟨i+1,Nat.succ_lt_succ hi⟩).trans (row_sum d i hi t.1 t.2 ht.dim)
  refine Eq.trans (reindex i t.1 (positive w)) ?_
  refine Eq.trans (omit_zero (fun j => bit i (t.1.getD j [])) v hz) ?_
  rw [List.map_map]
  exact he

theorem update_sublist (d : ℕ) (t : Table) (ht : Valid t) :
    List.Sublist (update d t).1 t.1 := by
  let w := shifted (matrix d t.1,t.2)
  let v := (List.range w.length).map fun j => (j,w.getD j 0)
  have inc : List.Sublist (positive w) v := List.filter_sublist
  have eq : v.map (fun z => t.1.getD z.1 []) = t.1 := by
    have size : w.length = t.1.length := (shifted_length _).trans ht.dim
    apply List.ext_getElem
    · simp [v,size]
    · intro j _ hj
      simp [v,hj]
  have h := inc.map (fun z => t.1.getD z.1 [])
  rw [eq] at h
  exact h

theorem semantic (d : ℕ) (u : Table) (hu : Valid u) (n : ℕ) :
    let t := (step d)^[n] u
    List.Sublist t.1 u.1 ∧ ∀ i < d, marginal i t = marginal i u := by
  induction n with
  | zero => exact ⟨List.Sublist.refl _,fun _ _ => rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hv := (run d u hu n).valid
    dsimp only
    unfold step
    split
    next wide =>
      exact ⟨(update_sublist d _ hv).trans ih.1,
        fun i hi => (update_marginal d i hi _ hv wide).trans (ih.2 i hi)⟩
    next => exact ih

/-- At most d+1 original outcomes suffice. Every one of the d marginals
is preserved simultaneously, independently of any cost vector. -/
theorem compress_spec (d : ℕ) (u : Table) (hu : Valid u) :
    let t := compress d u
    Valid t ∧ t.1.length ≤ d+1 ∧ List.Sublist t.1 u.1 ∧
      ∀ i < d, marginal i t = marginal i u :=
  ⟨(run d u hu _).valid,small d u hu,semantic d u hu _⟩

#print axioms compress_spec
end WTAP.Frontier.Compress
