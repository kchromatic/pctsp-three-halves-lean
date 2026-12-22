module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeMultiPortTapeSpecV11

@[expose] public section

namespace PCTSP.RuntimeMultiPortTape
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeMultiPortLabels (AV offset portVal portEmb)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ}
variable (g : Graph V E) (Y : Finset V) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (Bs : List (Finset V)) (c z : E → ℚ) (q : Finset V → ℕ)
variable (hn : Bs.Nodup) (hb : Contraction.Blocks Bs.toFinset)
variable (ht : ∀ C ∈ Bs.toFinset, Disjoint Y C)
local notation "raw" => (RuntimeCompactTape.pack g Y v k Bs c z,Bs.map fun C => (q C : ℚ))
local notation "B" => Bs.toFinset
local notation "W" => (2*(ne+1))
local notation "p" => (ports q Bs ne)
local notation "N" => (nv+(W+1)*Bs.length)
local notation "T" => (Compact.terminals (CompactMultiPort.livePorts B p) (MultiPortV6.terms p (TwinStep.tags Y) B))
local notation "φ" => (portEmb v Bs p W (ports_le Bs q) hb)

include ht in
theorem multi_term_cases (a : AV Bs p) (ha : a ∈ T) :
    (∃ u ∈ Y, a.val = MultiPortV6.center p {u} ∧ Contraction.Uncovered B u) ∨
    a.val ∈ MultiPortV6.leaves p B := by
  have hh : a.val ∈ MultiPortV6.terms p (TwinStep.tags Y) B := (mem_filter.mp ha).2
  rcases mem_union.mp hh with h|h
  · obtain ⟨C,hC,he⟩ := mem_image.mp h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hC
    exact Or.inl ⟨u,hu,he.symm,fun C hC => disjoint_left.mp (ht C hC) hu⟩
  · exact Or.inr h

include hn hb ht in
theorem terminal_mask :
    terminals raw = mask (Equiv.refl (Fin N)) ((T).map φ) := by
  let L := terminals raw
  let R := mask (Equiv.refl (Fin N)) ((T).map φ)
  have hlen : L.length = N := by simp [L,terminals]
  have hR : R.length = N := List.length_ofFn
  have hget (i : Fin N) : L.getD i.val false = decide (i ∈ (T).map φ) := by
    have hiL : i.val < L.length := by simpa [hlen] using i.isLt
    have hbit : L.getD i.val false =
        if i.val < nv then (mask v Y).getD i.val false else activeLeaf raw i.val := by
      rw [List.getD_eq_getElem _ _ hiL]
      simp [L,terminals,RuntimeCompactTape.pack,n,RuntimeCompactTape.n]
    by_cases hi : i.val < nv
    · let u := v.symm ⟨i.val,hi⟩
      have hu : (v u).val = i.val := by simp [u]
      have hleft : L.getD i.val false = decide (u ∈ Y) := by rw [hbit,if_pos hi,← hu,mask_get]
      have hh : i ∈ (T).map φ ↔ u ∈ Y := by
        constructor
        · intro h
          obtain ⟨a,ha,hai⟩ := mem_map.mp h
          rcases multi_term_cases Y Bs q ht a ha with ⟨w,hw,he,hfree⟩|hleaf
          · have hval : (φ a).val = (v w).val := by
              change portVal v Bs p W a.val = _
              rw [he,RuntimeMultiPortLabels.portVal_free v Bs p W w hfree]
            have hwu : (v w).val = (v u).val := by rw [← hval,hai,hu]
            have hw' := v.injective (Fin.ext hwu)
            rwa [← hw']
          · have ha' := activeLeaf_live g Y v k Bs c z q hb a
            have hval : (φ a).val = portVal v Bs p W a.val := rfl
            rw [← hval,hai] at ha'
            simp [activeLeaf,show ¬ nv ≤ i.val by omega,hleaf] at ha'
        · intro huY
          have hmem : MultiPortV6.center p {u} ∈ MultiPortV6.terms p (TwinStep.tags Y) B :=
            mem_union_left _ (mem_image.mpr ⟨{u},mem_image.mpr ⟨u,huY,rfl⟩,rfl⟩)
          let a : AV Bs p := ⟨_, CompactMultiPort.terminals_live B p Y ht hmem⟩
          refine mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hmem⟩,?_⟩
          apply Fin.ext
          change portVal v Bs p W (MultiPortV6.center p {u}) = i.val
          rw [RuntimeMultiPortLabels.portVal_free v Bs p W u (fun C hC => disjoint_left.mp (ht C hC) huY),hu]
      rw [hleft]
      simpa only [decide_eq_decide] using hh.symm
    · have hleft : L.getD i.val false = activeLeaf raw i.val := by rw [hbit,if_neg hi]
      have hh : activeLeaf raw i.val = true ↔ i ∈ (T).map φ := by
        constructor
        · intro hact
          have hin : nv ≤ i.val := by omega
          have hdiv : (i.val-nv)/(W+1) < Bs.length := by
            apply (Nat.div_lt_iff_lt_mul (by positivity)).2
            have hsub : i.val-nv < (W+1)*Bs.length := by have := i.isLt; omega
            exact hsub.trans_eq (Nat.mul_comm _ _)
          let j : Fin Bs.length := ⟨(i.val-nv)/(W+1),hdiv⟩
          let C := Bs[j.val]
          have hC : C ∈ Bs := List.getElem_mem j.isLt
          have hidx : Bs.idxOf C = j.val := List.get_idxOf hn j
          have hcap : cap raw j.val = p C := cap_pack g Y v k Bs c z q j
          have ha : 0 < (i.val-nv)%(W+1) ∧ (i.val-nv)%(W+1) ≤ p C := by
            simpa [activeLeaf,hin,i.isLt,leafIndex,blockIndex,← hcap,j] using hact
          let t : Fin (p C) := ⟨(i.val-nv)%(W+1)-1,by omega⟩
          have hm : MultiPortV6.leaf p C t ∈ MultiPortV6.leaves p B :=
            (MultiPortV6.leaf_mem C t).2 (List.mem_toFinset.mpr hC)
          let a : AV Bs p := ⟨_,mem_union_right _ hm⟩
          refine mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,mem_union_right _ hm⟩,?_⟩
          apply Fin.ext
          change portVal v Bs p W (MultiPortV6.leaf p C t) = i.val
          rw [MultiPortV6.leaf,RuntimeMultiPortLabels.portVal_block v Bs p W C (some t) hC,hidx]
          simp only [offset,Option.elim_some]
          dsimp only [j,t]
          have := Nat.mod_add_div (i.val-nv) (W+1)
          omega
        · intro hm
          obtain ⟨a,ha,hai⟩ := mem_map.mp hm
          rcases multi_term_cases Y Bs q ht a ha with ⟨w,hw,he,hfree⟩|hleaf
          · have hval : (φ a).val = (v w).val := by
              change portVal v Bs p W a.val = _
              rw [he,RuntimeMultiPortLabels.portVal_free v Bs p W w hfree]
            rw [hai] at hval
            have := (v w).isLt
            omega
          · have hval : (φ a).val = portVal v Bs p W a.val := rfl
            have ha' := activeLeaf_live g Y v k Bs c z q hb a
            rw [← hval,hai] at ha'
            simpa [hleaf] using ha'
      rw [hleft]
      exact Bool.eq_iff_iff.mpr (hh.trans (by simp))
  change L = R
  apply List.ext_getElem
  · rw [hlen,hR]
  · intro j hj hj'
    have h' : j < N := by simpa [hlen] using hj
    rw [← List.getD_eq_getElem _ false hj,← List.getD_eq_getElem _ false hj',hget ⟨j,h'⟩]
    symm
    exact mask_get (Equiv.refl (Fin N)) ((T).map φ) ⟨j,h'⟩

#print axioms terminal_mask
end PCTSP.RuntimeMultiPortTape
