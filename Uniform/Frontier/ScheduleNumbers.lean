module

public import Uniform.Frontier.Bonus

@[expose] public section


/-!
Numerical arrays for the schedule LP. The elementary mode needs no
branch table. For the strong mode the additional input consists of the
selected bonus curves in edge and visit order. These data are not an LP
solution. Branch selection is a separate algorithmic obligation.
-/
namespace WTAP.Frontier.ScheduleData
open WTAP.Time Trimming

abbrev Pricing := Bool × List (List (List ℕ))
abbrev Job := Context × Pricing

def factor (s : Bool) : ℕ := if s then 547358 else 323
def denominator (z : Job) := (if z.2.1 then 1000000 else 500) * z.1.2.1
def tolerance (z : Job) := (if z.2.1 then 48711 else 25) * z.1.2.1
def banks (z : Job) := z.1.2.2.map fun p => 2 * factor z.2.1 * p.2.1

def demand (z : Job) (e i : ℕ) :=
  let c := counts z.1.2.2 e i
  let curve := (z.2.2.getD e []).getD i []
  let reward := if z.2.1 then payout curve z.1.2.1 c.2.2 else 25 * c.2.2
  factor z.2.1 * c.2.1 + min (factor z.2.1 * c.1) reward

variable (I : Input)

def pricing : Schedule.Mode (Fin I.e) → Pricing
  | .elementary => (false,[])
  | .strong rows => (true,List.ofFn fun e => List.ofFn fun i : Fin I.N =>
      Branch.table (rows e i.val))

variable (m : Schedule.Mode (Fin I.e))
noncomputable section

def job : Job := (context I.raw,pricing I m)
def arrays := (table I).compile m

theorem grid_eq : (job I m).1.2.1 = (table I).D := by
  rw [job,context,materialize_spec]

theorem factor_eq : factor (job I m).2.1 = m.num := by cases m <;> rfl

theorem denominator_spec : denominator (job I m) = (arrays I m).D := by
  rw [denominator,grid_eq]
  cases m <;> rfl

theorem tolerance_spec : tolerance (job I m) = (arrays I m).tolerance := by
  rw [tolerance,grid_eq]
  cases m <;> rfl

theorem banks_spec : banks (job I m) = (pieces I).map (arrays I m).bank := by
  rw [banks,factor_eq,show (job I m).1 = context I.raw from rfl,pieces_spec,List.map_map]
  rfl

theorem demand_spec (e : Fin I.e) (i : Fin I.N) :
    demand (job I m) e.val i.val = (arrays I m).request e i := by
  have hc : counts (job I m).1.2.2 e.val i.val = triple ((table I).counts e i) :=
    counts_spec I e i
  simp only [demand,hc,grid_eq,factor_eq]
  cases m with
  | elementary => rfl
  | strong t =>
    simp only [job,pricing,Raw.tab_get,ite_true,payout_spec]
    rfl

#print axioms banks_spec
#print axioms demand_spec
end
end WTAP.Frontier.ScheduleData
