module

public import Uniform.Frontier.System

@[expose] public section


/-!
Input contract of the schedule LP compiler. The elementary instance
uses the original bits alone. Strong mode uses the selected curves.
The last theorem composes any verified procedure that selects them
from the computed context.
-/
namespace WTAP.Frontier.ScheduleData
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

def compileLP (p : Tape × Pricing) := system (context p.1,p.2)
def elementaryLP (x : Tape) := compileLP (x,false,[])
def selectedLP (select : Context → Pricing) (x : Tape) := compileLP (x,select (context x))

theorem compileLP_time : ComputableInPolyTime compileLP (encProd encBits pricingEnc) systemEnc :=
  system_time.comp ((context_time.comp (fst _ _)).prod (snd _ _))

theorem elementaryLP_time : ComputableInPolyTime elementaryLP encBits systemEnc :=
  compileLP_time.comp (id'.prod (const (false,[])))

theorem selectedLP_time {select : Context → Pricing}
    (h : ComputableInPolyTime select contextEnc pricingEnc) :
    ComputableInPolyTime (selectedLP select) encBits systemEnc :=
  compileLP_time.comp (id'.prod (h.comp context_time))

variable (I : Input) [DecidableEq (Piece I)]

theorem compileLP_spec (m : Schedule.Mode (Fin I.e)) :
    compileLP (I.raw,pricing I m) = serializeSystem I ((table I).compile m).system :=
  system_spec I m

theorem elementaryLP_spec :
    elementaryLP I.raw = serializeSystem I ((table I).compile .elementary).system :=
  compileLP_spec I .elementary

theorem selectedLP_spec (m : Schedule.Mode (Fin I.e)) {select : Context → Pricing}
    (h : select (context I.raw) = pricing I m) :
    selectedLP select I.raw = serializeSystem I ((table I).compile m).system := by
  rw [selectedLP,h,compileLP_spec]

#print axioms compileLP_time
#print axioms compileLP_spec
#print axioms elementaryLP_time
#print axioms elementaryLP_spec
end WTAP.Frontier.ScheduleData
