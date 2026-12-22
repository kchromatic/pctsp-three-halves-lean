module

public import Uniform.Frontier.ScheduleTime

@[expose] public section


/-!
Serialize the complementary system in the verified row and column
orders. A suffix sums integer requests. Subtraction is truncated only
after forming the total supply and the entire suffix.
-/
namespace WTAP.Frontier.ScheduleData
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

def supply (z : Job) := (banks z).sum + tolerance z

def need (z : Job) (a : Address) :=
  ((List.range (vertices z.1)).map fun j =>
    if decide (a.2 ≤ j) then demand z a.1 j else 0).sum

def rhs (z : Job) := banks z ++ (addresses z.1).map fun a => supply z - need z a

abbrev SystemBits := ℕ × List ℕ × List Tape
abbrev systemEnc := encProd encNat (encProd (encList encNat) Compress.keysEnc)

def system (z : Job) : SystemBits := (denominator z,rhs z,matrix z.1)

theorem supply_time : ComputableInPolyTime supply jobEnc encNat :=
  binary_add' (binary_sum.comp banks_time) tolerance_time

theorem need_time : ComputableInPolyTime (fun z : Job × Address => need z.1 z.2)
    (encProd jobEnc addressEnc) encNat := by
  have v := vertices_time.comp (fst jobEnc addressEnc).fst'
  have p := fst (encProd jobEnc addressEnc) encUnary
  have j := snd (encProd jobEnc addressEnc) encUnary
  have h := unary_le.comp (p.snd'.snd'.prod j)
  exact binary_sum.comp (listTabulate (g := fun w : Job × Address => fun i =>
    if decide (w.2.2 ≤ i) then demand w.1 w.2.1 i else 0) v
    (h.ite (demand_time p.fst' p.snd'.fst' j) (const 0)))

theorem rhs_time : ComputableInPolyTime rhs jobEnc (encList encNat) := by
  have as := addresses_time.comp (id' (encIn := jobEnc)).fst'
  have rs := mapWithInput (f := fun z a => supply z - need z a) as
    (binary_sub' (supply_time.comp (fst _ _)) need_time)
  exact (listAppend encNat).comp (banks_time.prod rs)

theorem system_time : ComputableInPolyTime system jobEnc systemEnc :=
  denominator_time.prod (rhs_time.prod (matrix_time.comp (id' (encIn := jobEnc)).fst'))

variable (I : Input) (m : Schedule.Mode (Fin I.e))

theorem supply_spec : supply (job I m) = (arrays I m).supply := by
  rw [supply,banks_spec,tolerance_spec,pieces,List.map_ofFn,List.sum_ofFn,Schedule.Raw.supply]
  exact congrArg (· + (arrays I m).tolerance) (Equiv.sum_comp (order I) (arrays I m).bank)

theorem need_spec (a : Request I) :
    need (job I m) (point I a) = (arrays I m).need a.1 a.2 := by
  have hv : vertices (job I m).1 = I.N := vertices_spec I
  rw [need,hv,Schedule.Raw.need,Codec.tabulate (g := fun j : Fin I.N =>
      if a.2 ≤ j then (arrays I m).request a.1 j else 0)
    (fun j => by by_cases h : a.2.val ≤ j.val <;> simp [point,Fin.le_def,h,demand_spec]),List.sum_ofFn]

variable [DecidableEq (Piece I)]

theorem rhs_spec : rhs (job I m) = (rows I).map (arrays I m).system.rhs := by
  have ha : addresses (job I m).1 = (requests I).map (point I) := addresses_spec I
  simp only [rhs,banks_spec,ha,supply_spec,rows,both,List.map_append,List.map_map,
    Function.comp_def,need_spec,Schedule.Raw.system,Sum.elim_inl,Sum.elim_inr]

noncomputable def serializeSystem (s : Schedule.System (Column I) (Constraint I)) : SystemBits :=
  (s.den,(rows I).map s.rhs,(rows I).map fun r => (columns I).map fun c => s.entry c r)

theorem system_spec : system (job I m) = serializeSystem I (arrays I m).system := by
  rw [system,denominator_spec,rhs_spec]
  exact congrArg (fun mat => ((arrays I m).D,(rows I).map (arrays I m).system.rhs,mat))
    (matrix_spec I (arrays I m) rfl rfl)

#print axioms system_time
#print axioms system_spec
end WTAP.Frontier.ScheduleData
