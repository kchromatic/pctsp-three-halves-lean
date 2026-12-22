module

public import Uniform.Frontier.FromTable

@[expose] public section


/-!
The three schedule counters in the computed row order. Mass comes from
the union of the two retained masks. The full left arm determines which
activation time to use, as in the schedule definition.
-/
namespace WTAP.Frontier.ScheduleData
open WTAP.Time Trimming

abbrev Counts := ℕ × ℕ × ℕ

def retained (r : Row) (e : ℕ) :=
  if r.2.2.2.2.1.2.getD e false || r.2.2.2.2.2.2.getD e false then r.2.1 else 0

def whenAt (r : Row) (e : ℕ) :=
  if r.2.2.1.2.getD e false then r.2.2.2.2.1.1 else r.2.2.2.2.2.1

def amounts (rs : List Row) (e : ℕ) (test : Row → Bool) :=
  (rs.map fun r => if test r then retained r e else 0).sum

def counts (rs : List Row) (e i : ℕ) : Counts :=
  (amounts rs e (fun r => decide (r.2.2.1.1 = i)),
   amounts rs e (fun r => decide (whenAt r e = i)),
   amounts rs e (fun r => decide (whenAt r e < i)))

def triple (c : Schedule.Counters) : Counts := (c.a,c.d,c.q)

theorem mask_mem {n : ℕ} (s : Finset (Fin n)) (e : Fin n) :
    (mask (outLab n) s).getD e.val false = true ↔ e ∈ s := by
  let : DecidableEq (Fin n) := fun u v => Classical.propDecidable (u = v)
  rw [mask,Raw.ofFn_outLab (fun j => decide (j ∈ s)),Raw.tab_get,decide_eq_true_eq]

variable (I : Input) (e : Fin I.e)

theorem retained_spec (p : Piece I) :
    retained (Trimming.entry I p) e.val = (table I).mass e p := by
  simp only [retained,Trimming.entry,slot,Bool.or_eq_true,mask_mem,Schedule.Table.mass]

theorem whenAt_spec (p : Piece I) :
    whenAt (Trimming.entry I p) e.val = ((table I).time e p).val := by
  simp only [whenAt,Trimming.entry,slot,mask_mem,Schedule.Table.time]
  split <;> rfl

theorem amounts_spec (test : Row → Bool) :
    amounts (materialize I.raw).2 e.val test =
      ∑ p, if test (Trimming.entry I p) then (table I).mass e p else 0 := by
  rw [amounts,materialize_spec,List.map_ofFn,List.sum_ofFn,← Equiv.sum_comp (order I)]
  exact Finset.sum_congr rfl fun j _ => by simp only [Function.comp_apply,retained_spec]

theorem counts_spec (i : Fin I.N) :
    counts (materialize I.raw).2 e.val i.val = triple ((table I).counts e i) := by
  simp only [counts,amounts_spec,decide_eq_true_eq,whenAt_spec,triple,Schedule.Table.counts]
  rfl

#print axioms counts_spec
end WTAP.Frontier.ScheduleData
