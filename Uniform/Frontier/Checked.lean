module

public import Uniform.Frontier.DecodeTime
public import Uniform.Frontier.EncodeTime

@[expose] public section


/-!
Enforce the invariants used for the pivot size bound before elimination.
Both time and space are now bounded for all arguments, including malformed
tables. The fallback is a single empty mask of weight one and width zero.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

def fits (l : ℕ) (ks : List Tape) := ks.all fun k => decide (k.length = l)

def check (x : Masks.Raw) : Bool :=
  let t := x.2.2
  decide (t.2.length = t.1.length) && decide (t.2.sum = 1) &&
    t.2.all (fun q => decide (0 < q)) && fits x.1 x.2.1 && fits x.1 t.1

theorem check_iff (x : Masks.Raw) : check x = true ↔
    Valid x.2.2 ∧ Masks.Sized x.1 x.2.1 ∧ Masks.Sized x.1 x.2.2.1 := by
  simp only [check,fits,Masks.Sized,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨⟨a,b,c⟩,d,e⟩,
    fun ⟨⟨a,b,c⟩,d,e⟩ => ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩⟩

def guardTable (x : Masks.Raw) : Masks.Input :=
  if h : check x then ⟨x,(check_iff x).mp h⟩ else
    ⟨(0,[],[[]],[1]),(check_iff _).mp (by simp [check,fits])⟩

theorem fits_time {α : Type} {enc : α ↪ Tape} {l : α → ℕ} {ks : α → List Tape}
    (hl : ComputableInPolyTime l enc encUnary) (hk : ComputableInPolyTime ks enc keysEnc) :
    ComputableInPolyTime (fun x => fits (l x) (ks x)) enc encBool :=
  allWithInput (test := fun x (k : Tape) => decide (k.length = l x)) hk
    (((length_list encBool).comp (snd _ _)).decide_eq' (hl.comp (fst _ _)))

theorem check_time : ComputableInPolyTime check Masks.rawEnc encBool := by
  have x := id' (encIn := Masks.rawEnc)
  have ks := x.snd'.snd'.fst'
  have w := x.snd'.snd'.snd'
  have dim := ((length_list encRat).comp w).decide_eq' ((length_list keyEnc).comp ks)
  have mass := (rat_sum.comp w).decide_eq' (const 1)
  have pos := allWithInput (test := fun _ q => decide (0 < q)) w
    (rat_lt.comp ((const 0).prod (snd _ _)))
  have valid := bool_and.comp ((bool_and.comp (dim.prod mass)).prod pos)
  have h := bool_and.comp (valid.prod (fits_time x.fst' x.snd'.fst'))
  exact bool_and.comp (h.prod (fits_time x.fst' ks))

theorem guard_time : ComputableInPolyTime guardTable Masks.rawEnc Masks.enc := by
  apply (check_time.ite id' (const (0,[],[[]],[1]))).of_enc_eq
  intro x
  by_cases h : check x = true <;> simp [guardTable,Masks.enc,h]

def checkedReduce (x : Masks.Raw) : Data :=
  let p := (guardTable x).val
  Masks.reduce p.1 p.2.1 p.2.2

theorem checkedReduce_time : ComputableInPolyTime checkedReduce Masks.rawEnc tableEnc :=
  Masks.reduce_time.comp guard_time

theorem checkedReduce_eq {l : ℕ} {rs : List Tape} {t : Data}
    (ht : Valid t) (hr : Masks.Sized l rs) (hs : Masks.Sized l t.1) :
    checkedReduce (l,rs,t) = Masks.reduce l rs t := by
  have h := (check_iff (l,rs,t)).mpr ⟨ht,hr,hs⟩
  simp only [checkedReduce,guardTable,dite_eq_left h]

#print axioms checkedReduce_time
end WTAP.Frontier.Codec
