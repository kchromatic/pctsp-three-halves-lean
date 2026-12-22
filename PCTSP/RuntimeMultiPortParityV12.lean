module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeMultiPortTapeSpecV11

@[expose] public section

namespace PCTSP.RuntimeMultiPortTape
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeMultiPortLabels (AE edgeIndex edgeEmb stride_inj stride_lt)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ}
variable (g : Graph V E) (Y : Finset V) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (Bs : List (Finset V)) (c z : E → ℚ) (q : Finset V → ℕ)
variable (hn : Bs.Nodup) (hb : Contraction.Blocks Bs.toFinset)
local notation "raw" => (RuntimeCompactTape.pack g Y v k Bs c z,Bs.map fun C => (q C : ℚ))
local notation "B" => Bs.toFinset
local notation "G" => TwinStep.contract g B
local notation "W" => (2*(ne+1))
local notation "p" => (ports q Bs ne)
local notation "D" => ((W*W)*ne+W*Bs.length)
local notation "ψ" => (edgeEmb k Bs g p W (ports_le Bs q))

/-- The compact graph retains every external pair of ports of every edge. -/
def multiCopy (e : E) (i : Fin (p ((G).a e))) (j : Fin (p ((G).b e))) : AE Bs g p :=
  ⟨.inl ⟨e,(i,j)⟩,by simp [CompactMultiPort.liveEdges]⟩

theorem multiCopy_label (e : E) (i : Fin (p ((G).a e))) (j : Fin (p ((G).b e))) :
    (ψ (multiCopy g Bs q e i j)).val = (W*W)*(k e).val + W*i.val+j.val := rfl

theorem multiCopy_image (I : Finset (AE Bs g p)) (e : E)
    (i : Fin (p ((G).a e))) (j : Fin (p ((G).b e))) :
    (Sum.inl ⟨e,(i,j)⟩ : MultiPortV6.Edge G p) ∈ I.image Subtype.val ↔
      multiCopy g Bs q e i j ∈ I := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := mem_image.mp h
    rwa [Subtype.ext (show f.val = (multiCopy g Bs q e i j).val from he)] at hf
  · intro h
    exact mem_image.mpr ⟨_,h,rfl⟩

include hn hb in
theorem validCopy_pack (e : E) (r : ℕ) :
    validCopy raw (k e).val r = true ↔ r/W < p ((G).a e) ∧ r%W < p ((G).b e) := by
  simp [validCopy,RuntimeCompactTape.record_pack,P_pack,count_pack g Y v k Bs c z q hn hb,
    TwinStep.contract]

include hn hb in
theorem selectedCopy_pack (I : Finset (Fin D)) (e : E)
    (i : Fin (p ((G).a e))) (j : Fin (p ((G).b e))) :
    selectedCopy raw (mask (Equiv.refl (Fin D)) I) (k e).val (W*i.val+j.val) = true
      ↔ ψ (multiCopy g Bs q e i j) ∈ I := by
  have hi := i.isLt.trans_le (ports_le Bs q _)
  have hj := j.isLt.trans_le (ports_le Bs q _)
  have hdiv := row_div_mod hj (i := i.val)
  have hv : validCopy raw (k e).val (W*i.val+j.val) = true :=
    (validCopy_pack g Y v k Bs c z q hn hb e _).2 ⟨by simpa [hdiv.1] using i.isLt,by simpa [hdiv.2] using j.isLt⟩
  have hh : flatIndex raw (k e).val (W*i.val+j.val) = (ψ (multiCopy g Bs q e i j)).val := by
    rw [multiCopy_label]
    simp [flatIndex,add_assoc]
  simp only [selectedCopy,hv,Bool.true_and,hh]
  have hg := mask_get (Equiv.refl (Fin D)) I (ψ (multiCopy g Bs q e i j))
  change (mask (Equiv.refl (Fin D)) I).getD (ψ (multiCopy g Bs q e i j)).val false =
    decide (ψ (multiCopy g Bs q e i j) ∈ I) at hg
  rw [hg]
  simp

include hn hb in
theorem multiplicity_pack (I : Finset (Fin D)) (e : E) :
    ((List.range (W*W)).filter (selectedCopy raw (mask (Equiv.refl (Fin D)) I) (k e).val)).length =
      MultiPortV6.multiplicity G p ((RuntimeEdgePadding.pull ψ I).image Subtype.val) e := by
  classical
  let S := (List.range (W*W)).filter (selectedCopy raw (mask (Equiv.refl (Fin D)) I) (k e).val)
  let f : (Fin (p ((G).a e)) × Fin (p ((G).b e))) ↪ ℕ :=
    ⟨fun a => W*a.1.val+a.2.val,fun a b hab => by
      obtain ⟨hi,hj⟩ := stride_inj (a.2.isLt.trans_le (ports_le Bs q _))
        (b.2.isLt.trans_le (ports_le Bs q _)) hab
      exact Prod.ext (Fin.ext hi) (Fin.ext hj)⟩
  let F : Finset (Fin (p ((G).a e)) × Fin (p ((G).b e))) :=
    univ.filter (fun a => ψ (multiCopy g Bs q e a.1 a.2) ∈ I)
  have hS : S.toFinset = F.map f := by
    ext r
    simp only [S,List.mem_toFinset,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨hr,hs⟩
      have hv : validCopy raw (k e).val r = true := by
        have hs' := hs
        simp only [selectedCopy,Bool.and_eq_true] at hs'
        exact hs'.1
      obtain ⟨h1,h2⟩ := (validCopy_pack g Y v k Bs c z q hn hb e r).1 hv
      let i : Fin (p ((G).a e)) := ⟨r/W,h1⟩
      let j : Fin (p ((G).b e)) := ⟨r%W,h2⟩
      have hf : f (i,j) = r := by
        change W*(r/W)+r%W = r
        simpa only [Nat.add_comm] using Nat.mod_add_div r W
      refine mem_map.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,?_⟩,hf⟩
      apply (selectedCopy_pack g Y v k Bs c z q hn hb I e i j).1
      simpa only [show W*i.val+j.val = r from hf] using hs
    · intro hr
      obtain ⟨a,ha,hr⟩ := mem_map.mp hr
      have hm := (mem_filter.mp ha).2
      have hlt : f a < W*W := stride_lt (a.2.isLt.trans_le (ports_le Bs q _)) (a.1.isLt.trans_le (ports_le Bs q _))
      refine ⟨by simpa only [hr] using hlt,?_⟩
      rw [← hr]
      exact (selectedCopy_pack g Y v k Bs c z q hn hb I e a.1 a.2).2 hm
  have hnS : S.Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnS,hS,Finset.card_map]
  unfold F MultiPortV6.multiplicity
  simp only [multiCopy_image,RuntimeEdgePadding.pull,mem_filter,mem_univ,true_and]
  rw [← Fintype.sum_prod_type']
  exact (Finset.sum_boole _ _).symm

include hn hb in
theorem parity_decode (I : Finset (Fin D)) :
    parityMask raw (mask (Equiv.refl (Fin D)) I) =
      mask k (CompactMultiPort.decoded g B p (RuntimeEdgePadding.pull ψ I)) := by
  have hh (e : E) : (parityMask raw (mask (Equiv.refl (Fin D)) I)).getD (k e).val false =
      (mask k (CompactMultiPort.decoded g B p (RuntimeEdgePadding.pull ψ I))).getD (k e).val false := by
    have hget : (parityMask raw (mask (Equiv.refl (Fin D)) I)).getD (k e).val false =
        parityBit raw (mask (Equiv.refl (Fin D)) I) (k e).val := by
      simp [parityMask,(k e).isLt]
    rw [hget,mask_get]
    unfold parityBit CompactMultiPort.decoded MultiPortV6.projectParity
    simp only [P_pack,mem_filter,mem_univ,true_and]
    rw [multiplicity_pack g Y v k Bs c z q hn hb I e]
  apply List.ext_getElem
  · simp [parityMask,mask]
  · intro i hi hj
    have hi' : i < ne := by simpa [mask] using hj
    let j : Fin ne := ⟨i,hi'⟩
    have h := hh (k.symm j)
    simp only [Equiv.apply_symm_apply] at h
    change (parityMask raw _).getD i false = (mask k _).getD i false at h
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at h
    exact h

#print axioms parity_decode
end PCTSP.RuntimeMultiPortTape
