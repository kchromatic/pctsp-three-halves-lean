module

public import Uniform.Frontier.PieceOrder
public import Uniform.Frontier.StagesTime
public import Uniform.Frontier.TableSpec

@[expose] public section


/-!
A single raw-bit computation materializes the integer schedule table.
Rows contain parent index, right endpoint, width, and four (stage, mask)
columns. The first two columns are full arms and the last two retained.
-/
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw Price Turing.MultiTapeTM ComputableInPolyTime

abbrev Slot := ℕ × Tape
abbrev Row := Id × ℕ × Slot × Slot × Slot × Slot
abbrev slotEnc := encProd encUnary Compress.keyEnc
abbrev rowEnc := encProd idEnc (encProd encNat
  (encProd slotEnc (encProd slotEnc (encProd slotEnc slotEnc))))
abbrev tableEnc := encProd encNat (encList rowEnc)

def option (x : Prepared) (a : Id) (c : Choice) : Slot :=
  (stage x a.1 a.2 c,segment x a.1 a.2 c)

def row (x : Prepared) (a : Id) : Row :=
  (a,width x a.1 a.2,option x a (false,false),option x a (false,true),
    option x a (true,false),option x a (true,true))

def materialize (raw : Tape) :=
  let x := prepare raw
  (x.2.2.1,(ids x).map (row x))

def parents (raw : Tape) := (materialize raw).2.map fun r => r.1.1

theorem option_time (c : Choice) :
    ComputableInPolyTime (fun z : Prepared × Id => option z.1 z.2 c)
      (encProd preparedEnc idEnc) slotEnc := by
  have x := fst preparedEnc idEnc
  have a := snd preparedEnc idEnc
  exact (stage_time x a.fst' a.snd' c).prod (segment_time x a.fst' a.snd' c)

theorem row_time : ComputableInPolyTime (fun z : Prepared × Id => row z.1 z.2)
    (encProd preparedEnc idEnc) rowEnc := by
  have x := fst preparedEnc idEnc
  have a := snd preparedEnc idEnc
  exact a.prod ((width_time x a.fst' a.snd').prod
    ((option_time (false,false)).prod ((option_time (false,true)).prod
      ((option_time (true,false)).prod (option_time (true,true))))))

theorem materialize_time : ComputableInPolyTime materialize encBits tableEnc :=
  prepare_time.snd'.snd'.fst'.prod ((mapWithInput (f := row) ids_time row_time).comp prepare_time)

theorem parents_time : ComputableInPolyTime parents encBits scoresEnc :=
  (ComputableInPolyTime.map ((id' (encIn := rowEnc)).fst'.fst')).comp materialize_time.snd'

noncomputable section
variable (I : Input)

def order : Fin (Fintype.card (Piece I)) ≃ Piece I := (order_exists I).choose
def table : Schedule.Table (Piece I) (Fin I.e) I.N :=
  (trimData I).table (tree I).src (birth I)

def slot (p : Piece I) (c : Choice) : Slot :=
  (((table I).stage p c).val,mask (outLab I.e) ((table I).seg p c))

def entry (p : Piece I) : Row :=
  (tag I p,(table I).weight p,slot I p (false,false),slot I p (false,true),
    slot I p (true,false),slot I p (true,true))

theorem option_eq (p : Piece I) (c : Choice) :
    option (prepare I.raw) (tag I p) c = slot I p c := by
  rw [option,tag,stage_eq,segment_eq]
  rfl

theorem row_eq (p : Piece I) : row (prepare I.raw) (tag I p) = entry I p := by
  have w : width (prepare I.raw) (tag I p).1 (tag I p).2 = (table I).weight p :=
    width_eq I p
  rw [row,w,option_eq,option_eq,option_eq,option_eq]
  rfl

theorem order_spec : ids (prepare I.raw) = List.ofFn (fun j => tag I (order I j)) :=
  (order_exists I).choose_spec

theorem materialize_spec :
    materialize I.raw = ((table I).D,List.ofFn fun j => entry I (order I j)) := by
  simp only [materialize,order_spec,List.map_ofFn,Function.comp_def,row_eq]
  rw [prepare_spec]
  rfl

theorem parents_spec : parents I.raw = Codec.parents (order I) (fun p => p.1) := by
  rw [parents,materialize_spec,List.map_ofFn]
  rfl

#print axioms materialize_time
#print axioms materialize_spec
#print axioms parents_time
#print axioms parents_spec
end
end WTAP.Frontier.Trimming
