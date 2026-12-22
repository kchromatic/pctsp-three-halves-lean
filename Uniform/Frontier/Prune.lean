module

public import Uniform.Frontier.DecisionInput

@[expose] public section


/-!
Greedy deletion of schedule columns. A true bit disables one column.
Each query appends a fresh diagonal block to the original system, so
the number of equations stays fixed throughout the scan.
-/
namespace WTAP.Frontier.Prune
open WTAP.Time Decision

def diagonal (n : ℕ) (mask : Tape) :=
  (List.range n).map fun i =>
    (List.range n).map fun j => decide (i = j) && mask.getD i false

def query (z : Data) (mask : Tape) : Data :=
  (z.1, z.2.1, z.2.2.1 ++ List.replicate z.1 0, z.2.2.2 ++ diagonal z.1 mask)

def step (oracle : Data → Bool) (z : Data) (s : ℕ × Tape) :=
  let trial := s.2.set s.1 true
  (s.1 + 1, if oracle (query z trial) then trial else s.2)

def run (oracle : Data → Bool) (z : Data) :=
  query z (((step oracle z)^[z.1] (0,List.replicate z.1 false)).2)

variable {I J : Type} (cols : List I) (rows : List J)
abbrev colsRows (rs : List J) (cs : List I) := ScheduleData.both rs cs

theorem colsRows_enum (hc : cols.Nodup) (mc : ∀ i, i ∈ cols)
    (hr : rows.Nodup) (mr : ∀ j, j ∈ rows) :
    (colsRows rows cols).Nodup ∧ ∀ a, a ∈ colsRows rows cols :=
  ScheduleData.enumerate_both hr hc mr mc

variable [DecidableEq I]

def disabled (S : Finset I) := cols.map fun i => decide (i ∉ S)

theorem disabled_all [Fintype I] :
    disabled cols Finset.univ = List.replicate cols.length false := by
  simp [disabled,List.map_const']

theorem disabled_set (hc : cols.Nodup) (S : Finset I) (i : Fin cols.length) :
    (disabled cols S).set i.val true = disabled cols (S.erase (cols.get i)) := by
  apply List.ext_getElem (by simp [disabled])
  intro j hj _
  have hj' : j < cols.length := by simpa [disabled] using hj
  have he : cols[j] = cols[i.val] ↔ i.val = j := by
    change cols.get ⟨j,hj'⟩ = cols.get i ↔ _
    rw [(List.nodup_iff_injective_get.mp hc).eq_iff, Fin.ext_iff, eq_comm]
  rw [List.getElem_set]
  by_cases h : i.val = j <;> simp [h,disabled,Finset.mem_erase,he]

omit [DecidableEq I] in
private theorem map_cols {α : Type} {f : ℕ → α} {g : I → α}
    (h : ∀ i : Fin cols.length, f i.val = g (cols.get i)) :
    (List.range cols.length).map f = cols.map g := by
  rw [Codec.tabulate (g := g ∘ cols.get) h, ← List.map_ofFn,List.ofFn_get]

theorem query_spec (A : Schedule.System I J) (hc : cols.Nodup) (S : Finset I) :
    query (encode cols rows A) (disabled cols S) =
      encode cols (colsRows rows cols) (A.restrict S) := by
  simp only [query,encode,colsRows,ScheduleData.both,List.map_append,List.map_map,
    Function.comp_def,Schedule.System.restrict,Sum.elim_inl,Sum.elim_inr,List.map_const']
  congr 4
  unfold diagonal
  apply map_cols
  intro i
  apply map_cols
  intro j
  have he : cols[j.val] = cols[i.val] ↔ i.val = j.val := by
    change cols.get j = cols.get i ↔ _
    rw [(List.nodup_iff_injective_get.mp hc).eq_iff,Fin.ext_iff,eq_comm]
  unfold disabled
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map]
  by_cases h : i.val = j.val <;> simp [he,h]

#print axioms query_spec
end WTAP.Frontier.Prune
