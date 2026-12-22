module

public import Uniform.Frontier.BreaksTime
public import Uniform.Frontier.Release

@[expose] public section


/-!
Physical order of pieces. Traverse links in input order and use the order
returned by endpoint deduplication within a link. The proof constructs a
bijection to TrimData.Label from the resulting list, including the empty
case. The machine needs neither the bijection nor a supplied parent list.
-/
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw Turing.MultiTapeTM ComputableInPolyTime

abbrev Id := ℕ × ℕ
abbrev idEnc := encProd encUnary encNat

def ids (x : Prepared) : List Id :=
  (List.range (links x)).flatMap fun l => (bounds x l).map (Prod.mk l)

theorem ids_time : ComputableInPolyTime ids preparedEnc (encList idEnc) := by
  have p := fst preparedEnc encUnary
  have i := snd preparedEnc encUnary
  exact flatMapWithInput (f := fun x l => (bounds x l).map (Prod.mk l))
    (ComputableInPolyTime.range.comp (links_time id'))
    (mapWithInput (f := fun z b => (z.2,b)) (bounds_time p i)
      ((i.comp (fst _ _)).prod (snd _ _)))

theorem ids_nodup (x : Prepared) : (ids x).Nodup := by
  rw [ids,List.nodup_flatMap]
  constructor
  · intro l _
    exact (unique x l).map (fun _ _ h => congrArg Prod.snd h)
  · apply List.nodup_range.imp
    intro l k h u hu hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,_,h'⟩ := List.mem_map.mp hv
    exact h (congrArg Prod.fst h'.symm)

theorem ids_bound (x : Prepared) : (ids x).length ≤ links x * (edges x + 1) := by
  rw [ids,List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (edges x+1) ?_).trans (by simp)
  intro k hk
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hk
  simpa only [List.length_map] using count x l

variable (I : Input)
abbrev Piece := (trimData I).Label

def tag (p : Piece I) : Id := (p.1.val,p.2.val)

theorem tag_inj : Function.Injective (tag I) := by
  rintro ⟨l,a⟩ ⟨k,b⟩ h
  obtain rfl : l = k := Fin.ext (congrArg Prod.fst h)
  obtain rfl : a = b := Subtype.ext (congrArg Prod.snd h)
  rfl

theorem ids_mem (a : Id) :
    a ∈ ids (prepare I.raw) ↔ ∃ p : Piece I, tag I p = a := by
  simp only [ids,links_eq,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨l,hl,b,hb,rfl⟩
    exact ⟨⟨⟨l,hl⟩,⟨b,(bounds_mem I ⟨l,hl⟩ b).mp hb⟩⟩,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p.1.val,p.1.isLt,p.2.val,(bounds_mem I p.1 _).mpr p.2.property,rfl⟩

theorem order_exists :
    ∃ lab : Fin (Fintype.card (Piece I)) ≃ Piece I,
      ids (prepare I.raw) = List.ofFn (fun j => tag I (lab j)) := by
  let xs := ids (prepare I.raw)
  have pick (i : Fin xs.length) := (ids_mem I (xs.get i)).mp (List.get_mem xs i)
  choose f hf using pick
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      exact (ids_nodup _).get_inj_iff.mp (by rw [← hf i,← hf j,h])
    · intro p
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((ids_mem I _).mpr ⟨p,rfl⟩)
      exact ⟨i,tag_inj I ((hf i).trans hi)⟩
  let eq := Equiv.ofBijective f bij
  have h : Fintype.card (Piece I) = xs.length := by
    rw [← Fintype.card_congr eq,Fintype.card_fin]
  refine ⟨(finCongr h).trans eq,?_⟩
  change xs = List.ofFn (fun j => tag I (f (finCongr h j)))
  apply List.ext_getElem
  · simp [h]
  intro j hj hk
  rw [List.getElem_ofFn,hf]
  rfl

#print axioms ids_time
#print axioms order_exists
end WTAP.Frontier.Trimming
