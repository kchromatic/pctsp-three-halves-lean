module

public import PCTSP.RuntimeGraphOpsV9

@[expose] public section

/-! Exact semantic bridge for compact mask and rational-vector primitives.
It uses only explicit label equivalences, not arbitrary orders or
noncomputable enumeration of graph sets. -/
namespace PCTSP.RuntimeGraphOps
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
variable {A V E : Type} {n m : ℕ}

section Masks
variable [DecidableEq A] (l : A ≃ Fin n)

@[simp] theorem mask_length (S : Finset A) : (mask l S).length = n := List.length_ofFn

theorem maskOr_mask (S T : Finset A) : maskOr (mask l S) (mask l T) = mask l (S ∪ T) := by
  unfold maskOr maskZip
  rw [mask_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨x,rfl⟩ := l.surjective i
  rw [mask_get,mask_get]
  simp

theorem maskAnd_mask (S T : Finset A) : maskAnd (mask l S) (mask l T) = mask l (S ∩ T) := by
  unfold maskAnd maskZip
  rw [mask_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨x,rfl⟩ := l.surjective i
  rw [mask_get,mask_get]
  simp

theorem maskDiff_mask (S T : Finset A) : maskDiff (mask l S) (mask l T) = mask l (S \ T) := by
  unfold maskDiff maskZip
  rw [mask_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨x,rfl⟩ := l.surjective i
  rw [mask_get,mask_get]
  simp

theorem maskXor_mask (S T : Finset A) :
    maskXor (mask l S) (mask l T) = mask l ((S \ T) ∪ (T \ S)) := by
  unfold maskXor maskZip
  rw [mask_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨x,rfl⟩ := l.surjective i
  rw [mask_get,mask_get]
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [hs,ht]

theorem maskCount_mask (T : Finset A) : maskCount (mask l T) = T.card := by
  have he : (WTAP.Frontier.ParityCut.terminals (mask l T)).toFinset = T.image fun i => (l i).val := by
    ext j
    simp only [WTAP.Frontier.ParityCut.terminals,List.mem_toFinset,List.mem_filter,List.mem_range,Finset.mem_image,mask_length]
    constructor
    · rintro ⟨hj,h⟩
      obtain ⟨x,hx⟩ := l.surjective ⟨j,hj⟩
      have hh : (l x).val = j := congrArg Fin.val hx
      rw [← hh,mask_get,decide_eq_true_eq] at h
      exact ⟨x,h,hh⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(l x).isLt, by rw [mask_get]; exact decide_eq_true hx⟩
  have hn : (WTAP.Frontier.ParityCut.terminals (mask l T)).Nodup := List.nodup_range.filter _
  change (WTAP.Frontier.ParityCut.terminals (mask l T)).length = T.card
  rw [← List.toFinset_card_of_nodup hn,he]
  exact Finset.card_image_of_injective _ (Fin.val_injective.comp l.injective)

theorem maskSubset_mask (S T : Finset A) :
    maskSubset (mask l S) (mask l T) = decide (S ⊆ T) := by
  rw [maskSubset,maskDiff_mask,maskCount_mask]
  simp [Finset.sdiff_eq_empty_iff_subset]

theorem maskDisjoint_mask (S T : Finset A) :
    maskDisjoint (mask l S) (mask l T) = decide (Disjoint S T) := by
  rw [maskDisjoint,maskAnd_mask,maskCount_mask]
  simp [Finset.disjoint_iff_inter_eq_empty]

theorem maskInsert_mask (S : Finset A) (a : A) :
    maskInsert (mask l S) (l a).val = mask l (insert a S) := by
  unfold maskInsert maskSet
  rw [mask_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨x,rfl⟩ := l.surjective i
  rw [mask_get]
  by_cases he : x = a
  · subst x; simp
  · simp [← Fin.ext_iff,he]

theorem maskErase_mask (S : Finset A) (a : A) :
    maskErase (mask l S) (l a).val = mask l (S.erase a) := by
  unfold maskErase maskSet
  rw [mask_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨x,rfl⟩ := l.surjective i
  rw [mask_get]
  by_cases he : x = a
  · subst x; simp
  · simp [← Fin.ext_iff,he]

theorem emptyMask_mask : emptyMask n = mask l ∅ := by
  simp [emptyMask,mask,List.ofFn_const]

theorem fullMask_mask [Fintype A] : fullMask n = mask l (univ : Finset A) := by
  simp [fullMask,mask,List.ofFn_const]

theorem singletonMask_mask (a : A) : singletonMask n (l a).val = mask l {a} := by
  rw [singletonMask,emptyMask_mask l,maskInsert_mask]
  rfl

theorem mask_inj : Function.Injective (mask l) := by
  intro S T h
  ext a
  have hh := congrArg (fun p : Mask => p.getD (l a).val false) h
  simpa only [mask_get,decide_eq_decide] using hh

end Masks

section Graph
variable [DecidableEq V] [DecidableEq E] [Fintype E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)

/-- Original graph encoding with graph IDs unary and capacities zero. -/
def netPack : Net := (n,List.ofFn fun i => (((v (g.a (k.symm i))).val,(v (g.b (k.symm i))).val),0))

@[simp] theorem netPack_length : (netPack g v k).2.length = m := List.length_ofFn
@[simp] theorem netPack_n : (netPack g v k).1 = n := rfl
@[simp] theorem netPack_record (e : E) :
    record (netPack g v k) (k e).val = (((v (g.a e)).val,(v (g.b e)).val),0) := by
  simp [record,netPack]

theorem netPack_encode [LinearOrder V] [Fintype V] (T : Finset V) (ht : Even T.card) :
    netPack g v k = encode (RuntimeOddCut.asWTAP g T ht) (fun _ => 0) v k := rfl

theorem edgesBy_mask (f : Bool × Bool → Bool) (S : Finset V) :
    edgesBy f (netPack g v k) (mask v S) =
      mask k (univ.filter fun e => f (decide (g.a e ∈ S),decide (g.b e ∈ S))) := by
  simp [edgesBy,netPack,List.map_ofFn,Function.comp_def,mask_get,mask]

theorem cutMask_mask (S : Finset V) : cutMask (netPack g v k) (mask v S) = mask k (g.cut S) := by
  rw [cutMask,edgesBy_mask]
  congr 1
  ext e
  simp only [mem_filter,mem_univ,true_and,Graph.cut]
  by_cases h1 : g.a e ∈ S <;> by_cases h2 : g.b e ∈ S <;> simp [h1,h2]

def internal (S : Finset V) : Finset E := univ.filter (fun e => g.a e ∈ S ∧ g.b e ∈ S)
def outside (S : Finset V) : Finset E := univ.filter (fun e => g.a e ∉ S ∧ g.b e ∉ S)
def touches (S : Finset V) : Finset E := univ.filter (fun e => g.a e ∈ S ∨ g.b e ∈ S)

theorem internalMask_mask (S : Finset V) : internalMask (netPack g v k) (mask v S) = mask k (internal g S) := by
  rw [internalMask,edgesBy_mask]
  congr 1

theorem outsideMask_mask (S : Finset V) : outsideMask (netPack g v k) (mask v S) = mask k (outside g S) := by
  rw [outsideMask,edgesBy_mask]
  congr 1

theorem touchMask_mask (S : Finset V) : touchMask (netPack g v k) (mask v S) = mask k (touches g S) := by
  rw [touchMask,edgesBy_mask]
  congr 1

end Graph

section Values
variable (l : A ≃ Fin n)
abbrev values (z : A → ℚ) : List ℚ := RuntimeActiveData.costList l z

@[simp] theorem values_length (z : A → ℚ) : (values l z).length = n := List.length_ofFn
@[simp] theorem values_get (z : A → ℚ) (a : A) : (values l z).getD (l a).val 0 = z a := by
  simp [values,RuntimeActiveData.costList]

theorem ratZip_values (f : ℚ × ℚ → ℚ) (a b : A → ℚ) :
    ratZip f (values l a) (values l b) = values l (fun x => f (a x,b x)) := by
  unfold ratZip
  rw [values_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨x,rfl⟩ := l.surjective i
  rw [values_get,values_get]
  simp

theorem ratAddVec_values (a b : A → ℚ) : ratAddVec (values l a) (values l b) = values l (a+b) :=
  ratZip_values _ _ _ _
theorem ratSubVec_values (a b : A → ℚ) : ratSubVec (values l a) (values l b) = values l (a-b) :=
  ratZip_values _ _ _ _
theorem ratMulVec_values (a b : A → ℚ) : ratMulVec (values l a) (values l b) = values l (a*b) :=
  ratZip_values _ _ _ _
theorem ratDivVec_values (a b : A → ℚ) : ratDivVec (values l a) (values l b) = values l (a/b) :=
  ratZip_values _ _ _ _
theorem ratScale_values (q : ℚ) (a : A → ℚ) : ratScale q (values l a) = values l (fun x => q * a x) := by
  simp [ratScale,values,RuntimeActiveData.costList,List.map_ofFn,Function.comp_def]

theorem ratUpdate_values [DecidableEq A] (a : A → ℚ) (x : A) (q : ℚ) :
    ratUpdate (values l a) (l x).val q = values l (Function.update a x q) := by
  unfold ratUpdate
  rw [values_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨y,rfl⟩ := l.surjective i
  rw [values_get]
  by_cases h : y = x
  · subst y; simp
  · simp [← Fin.ext_iff,h]

theorem maskedValues_values [DecidableEq A] (S : Finset A) (a : A → ℚ) :
    maskedValues (mask l S) (values l a) = values l (fun x => if x ∈ S then a x else 0) := by
  unfold maskedValues
  rw [mask_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨x,rfl⟩ := l.surjective i
  rw [mask_get,values_get]
  simp

theorem sum_values [Fintype A] (a : A → ℚ) : (values l a).sum = ∑ x, a x := by
  rw [show values l a = List.ofFn (a ∘ l.symm) from rfl,List.sum_ofFn]
  exact (Fintype.sum_equiv l a _ (by simp)).symm

theorem maskedSum_mask [DecidableEq A] [Fintype A] (S : Finset A) (a : A → ℚ) :
    maskedSum (mask l S) (values l a) = mass a S := by
  rw [maskedSum,maskedValues_values,sum_values]
  simp [mass]

theorem ratDot_values [Fintype A] (a b : A → ℚ) :
    ratDot (values l a) (values l b) = cost a b := by
  rw [ratDot,ratMulVec_values,sum_values]
  rfl

end Values

theorem cutMass_mask [DecidableEq V] [DecidableEq E] [Fintype E]
    (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m) (S : Finset V) (z : E → ℚ) :
    cutMass (netPack g v k) (mask v S) (values k z) = mass z (g.cut S) := by
  rw [cutMass,cutMask_mask,maskedSum_mask]

#print axioms cutMass_mask
#print axioms maskSubset_mask
end PCTSP.RuntimeGraphOps
