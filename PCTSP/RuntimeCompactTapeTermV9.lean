module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeCompactTapeSpecV8

@[expose] public section

namespace PCTSP.RuntimeCompactTape
set_option linter.unusedSectionVars false
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ}

abbrev TermAV (Bs : List (Finset V)) := ↥(CompactTwins.livePorts Bs.toFinset)

section Labels
variable (g : Graph V E) (Y : Finset V) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
  (Bs : List (Finset V)) (c z : E → ℚ) (hn : Bs.Nodup)
  (ht : ∀ C ∈ Bs.toFinset, Disjoint Y C)
local notation "B" => Bs.toFinset
local notation "p" => pack g Y v k Bs c z
local notation "AV'" => TermAV Bs
local notation "N" => nv+2*Bs.length
local notation "T" => Compact.terminals (CompactTwins.livePorts B) (Twins.terms (TwinStep.tags Y) B)

include ht in
theorem term_uncovered (u : V) (hu : u ∈ Y) : Contraction.Uncovered B u :=
  fun C hC => disjoint_left.mp (ht C hC) hu

include ht in
/-- Each typed terminal is either the free port of an original terminal
or one of the two ports for an actual contracted block. -/
theorem term_cases (q : AV') (hq : q ∈ T) :
    (∃ u ∈ Y, q.val = ({u},false) ∧ Contraction.Uncovered B u) ∨ q.val.1 ∈ Bs := by
  have hh : q.val ∈ Twins.terms (TwinStep.tags Y) B :=
    (mem_filter.mp hq).2
  rcases mem_union.mp hh with h|h
  · obtain ⟨C,hC,he⟩ := mem_image.mp h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hC
    exact Or.inl ⟨u,hu,he.symm,term_uncovered Y Bs ht u hu⟩
  · exact Or.inr (List.mem_toFinset.mp (mem_product.mp h).1)

include ht in
theorem free_term_live (u : V) (hu : u ∈ Y) : ({u},false) ∈ CompactTwins.livePorts B := by
  have h := CompactTwins.port_mem B u false
  rw [TwinStep.fixed (term_uncovered Y Bs ht u hu)] at h
  simpa [Twins.port] using h

include hn ht in
/-- The extra unused original indices in the native graph are not
terminals. Every original terminal survives as a singleton, while every
block contributes exactly two genuine terminals. -/
theorem terminal_mask_general
    (φ : AV' ↪ Fin N)
    (hblock : ∀ q : AV', q.val.1 ∈ Bs →
      (φ q).val = nv+2*Bs.idxOf q.val.1+q.val.2.toNat)
    (hfree : ∀ (q : AV') (u : V), q.val = ({u},false) →
      Contraction.Uncovered B u → (φ q).val = (v u).val) :
    RuntimeCompactTape.terminals p =
      mask (Equiv.refl (Fin N)) ((T).map φ) := by
  let L := RuntimeCompactTape.terminals p
  let R := mask (Equiv.refl (Fin N)) ((T).map φ)
  have hL : L = mask v Y ++ List.replicate (2*Bs.length) true := by
    simp [L,RuntimeCompactTape.terminals,pack,b]
  have hlen : L.length = N := by rw [hL]; simp [mask]
  have hR : R.length = N := List.length_ofFn
  have hget (i : Fin N) : L.getD i.val false = decide (i ∈ (T).map φ) := by
    by_cases hi : i.val < nv
    · let u := v.symm ⟨i.val,hi⟩
      have hu : (v u).val = i.val := by simp [u]
      have hleft : L.getD i.val false = decide (u ∈ Y) := by
        have hiL : i.val < L.length := by simpa [hlen] using i.isLt
        rw [List.getD_eq_getElem _ _ hiL]
        have he : (mask v Y).length = nv := List.length_ofFn
        have hil : i.val < (mask v Y).length := by simpa [he] using hi
        simp only [hL,List.getElem_append_left hil]
        rw [← List.getD_eq_getElem _ false hil,← hu,mask_get]
      have hh : i ∈ (T).map φ ↔ u ∈ Y := by
        constructor
        · intro h
          obtain ⟨q,hq,hqi⟩ := mem_map.mp h
          rcases term_cases Y Bs ht q hq with ⟨w,hw,he,hfree'⟩|hblock'
          · have hval := hfree q w he hfree'
            have hwu : (v w).val = (v u).val := by
              rw [← hval,hqi,hu]
            have hw' := v.injective (Fin.ext hwu)
            rwa [← hw']
          · have hval := hblock q hblock'
            rw [hqi] at hval
            omega
        · intro huY
          let q : AV' := ⟨({u},false),free_term_live Y Bs ht u huY⟩
          refine mem_map.mpr ⟨q,?_,?_⟩
          · exact mem_filter.mpr ⟨mem_univ _,mem_union_left _
              (mem_image.mpr ⟨{u},mem_image.mpr ⟨u,huY,rfl⟩,rfl⟩)⟩
          · exact Fin.ext ((hfree q u rfl (term_uncovered Y Bs ht u huY)).trans hu)
      rw [hleft]
      simpa only [decide_eq_decide] using hh.symm
    · have hleft : L.getD i.val false = true := by
        have hiL : i.val < L.length := by simpa [hlen] using i.isLt
        rw [List.getD_eq_getElem _ _ hiL]
        have hh : (mask v Y).length ≤ i.val := by simp [mask]; omega
        simp only [hL,List.getElem_append_right hh,List.getElem_replicate]
      have hi' : nv ≤ i.val := Nat.le_of_not_gt hi
      let j : Fin Bs.length := ⟨(i.val-nv)/2,by have := i.isLt; omega⟩
      let s : Bool := decide ((i.val-nv)%2 = 1)
      let C := Bs[j.val]
      have hC : C ∈ Bs := List.getElem_mem j.isLt
      let q : AV' := ⟨(C,s),mem_union_right _ (mem_product.mpr ⟨List.mem_toFinset.mpr hC,mem_univ _⟩)⟩
      have hval : (φ q).val = i.val := by
        have hq := hblock q hC
        change (φ q).val = nv+2*Bs.idxOf C+s.toNat at hq
        have hidx : Bs.idxOf C = j.val := List.get_idxOf hn j
        rw [hq,hidx]
        dsimp [j,s]
        by_cases hs : (i.val-nv)%2 = 1 <;> simp [hs,Bool.toNat] <;> omega
      have hm : i ∈ (T).map φ := mem_map.mpr ⟨q,
        mem_filter.mpr ⟨mem_univ _,mem_union_right _
          (mem_product.mpr ⟨List.mem_toFinset.mpr hC,mem_univ _⟩)⟩,Fin.ext hval⟩
      rw [hleft]
      simp [hm]
  change L = R
  apply List.ext_getElem
  · rw [hlen,hR]
  · intro j hj hj'
    have h' : j < N := by simpa [hlen] using hj
    rw [← List.getD_eq_getElem _ false hj,← List.getD_eq_getElem _ false hj']
    rw [hget ⟨j,h'⟩]
    symm
    exact mask_get (Equiv.refl (Fin N)) ((T).map φ) ⟨j,h'⟩

#print axioms terminal_mask_general
end Labels
end PCTSP.RuntimeCompactTape
