module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeCompactTapeV8

@[expose] public section

namespace PCTSP.RuntimeCompactTape
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ}

def pack (g : Graph V E) (Y : Finset V) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
    (Bs : List (Finset V)) (c z : E → ℚ) : Input :=
  (( (nv,List.ofFn fun i => (((v (g.a (k.symm i))).val,(v (g.b (k.symm i))).val),0)),
      mask v Y),(Bs.map (mask v),(RuntimeActiveData.costList k c,RuntimeActiveData.costList k z)))

section Packed
variable (g : Graph V E) (Y : Finset V) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
  (Bs : List (Finset V)) (c z : E → ℚ)
local notation "p" => pack g Y v k Bs c z

@[simp] theorem n_pack : n p = nv := rfl
@[simp] theorem m_pack : m p = ne := by simp [m,pack]
@[simp] theorem b_pack : b p = Bs.length := by simp [b,pack]
@[simp] theorem contains_pack (u : V) (j : Fin Bs.length) :
    contains p (v u).val j.val = decide (u ∈ Bs[j.val]) := by
  simp only [contains,pack]
  have h : j.val < (Bs.map (mask v)).length := by simpa using j.isLt
  rw [List.getD_eq_getElem _ _ h, List.getElem_map]
  exact mask_get v _ u

@[simp] theorem record_pack (e : E) :
    record p.1.1 (k e).val = (((v (g.a e)).val,(v (g.b e)).val),0) := by
  simp [record,pack]

@[simp] theorem cost_pack (e : E) : p.2.2.1.getD (k e).val 0 = c e := by
  simp [pack,RuntimeActiveData.costList]

@[simp] theorem frac_pack (e : E) : p.2.2.2.getD (k e).val 0 = z e := by
  simp [pack,RuntimeActiveData.costList]

theorem owner_none (u : V) (hu : Contraction.Uncovered Bs.toFinset u) :
    owner p (v u).val = none := by
  apply List.find?_eq_none.mpr
  intro j hj
  have hj' : j < Bs.length := by simpa using hj
  rw [contains_pack g Y v k Bs c z u ⟨j,hj'⟩]
  simpa using hu _ (List.mem_toFinset.mpr (List.getElem_mem hj'))

theorem owner_some (hn : Bs.Nodup) (hb : Contraction.Blocks Bs.toFinset)
    (u : V) (j : Fin Bs.length) (hj : u ∈ Bs[j.val]) :
    owner p (v u).val = some j.val := by
  cases h : owner p (v u).val with
  | none =>
    have h' := List.find?_eq_none.mp h j.val (by simpa using j.isLt)
    rw [contains_pack g Y v k Bs c z u j] at h'
    simp [hj] at h'
  | some i =>
    have hi := List.mem_of_find?_eq_some h
    have hi' : i < Bs.length := by simpa using hi
    have hm := List.find?_some h
    rw [contains_pack g Y v k Bs c z u ⟨i,hi'⟩] at hm
    simp only [decide_eq_true_eq] at hm
    have he : Bs[i] = Bs[j.val] := by
      by_contra he
      exact disjoint_left.mp (hb _ (List.mem_toFinset.mpr (List.getElem_mem j.isLt))
        _ (List.mem_toFinset.mpr (List.getElem_mem hi')) he) hj hm
    have he' : (⟨i,hi'⟩ : Fin Bs.length) = j :=
      (List.nodup_iff_injective_get.mp hn) he
    exact congrArg some (congrArg Fin.val he')

theorem port_none (u : V) (s : Bool) (hu : Contraction.Uncovered Bs.toFinset u) :
    port p (v u).val s = (v u).val := by
  simp [port,owner_none g Y v k Bs c z u hu]

theorem port_some (hn : Bs.Nodup) (hb : Contraction.Blocks Bs.toFinset)
    (u : V) (j : Fin Bs.length) (hj : u ∈ Bs[j.val]) (s : Bool) :
    port p (v u).val s = nv+2*j.val+s.toNat := by
  simp [port,owner_some g Y v k Bs c z hn hb u j hj]

theorem mass_pack (j : Fin Bs.length) : cutMass p j.val = mass z (g.cut Bs[j.val]) := by
  unfold cutMass
  rw [m_pack]
  have h : (List.range ne).map (fun i => if crossing p j.val i then p.2.2.2.getD i 0 else 0) =
      List.ofFn (fun (i : Fin ne) => if k.symm i ∈ g.cut Bs[j.val] then z (k.symm i) else 0) := by
    apply WTAP.Frontier.Codec.tabulate
    intro i
    obtain ⟨e,rfl⟩ := k.surjective i
    simp only [crossing,record_pack,contains_pack,frac_pack,Equiv.symm_apply_apply]
    have he : e ∈ g.cut Bs[j.val] ↔
      (g.a e ∈ Bs[j.val] ∧ g.b e ∉ Bs[j.val]) ∨ (g.b e ∈ Bs[j.val] ∧ g.a e ∉ Bs[j.val]) :=
      mem_filter_univ _
    by_cases ha : g.a e ∈ Bs[j.val] <;> by_cases hd : g.b e ∈ Bs[j.val] <;> simp [he,ha,hd]
  rw [h,List.sum_ofFn]
  rw [← Fintype.sum_equiv k (fun e => if e ∈ g.cut Bs[j.val] then z e else 0) _ (by simp)]
  simp [mass,Finset.sum_filter]

end Packed

section Embedding
variable {W : Type} [DecidableEq W] [Fintype W]

def pushGraph (g : Graph V E) (φ : V ↪ W) : Graph W E := ⟨φ ∘ g.a,φ ∘ g.b⟩
def pullSet (φ : V ↪ W) (S : Finset W) : Finset V := univ.filter (fun v => φ v ∈ S)

theorem cut_push (g : Graph V E) (φ : V ↪ W) (S : Finset W) :
    (pushGraph g φ).cut S = g.cut (pullSet φ S) := by
  ext e
  simp only [Graph.cut,mem_filter,mem_univ,true_and,pushGraph,pullSet,Function.comp_apply]
  exact mem_filter_univ _

theorem card_push (φ : V ↪ W) (T : Finset V) (S : Finset W) :
    (T.map φ ∩ S).card = (T ∩ pullSet φ S).card := by
  have h : T.map φ ∩ S = (T ∩ pullSet φ S).map φ := by
    ext x
    simp [pullSet]
    grind
  rw [h,card_map]

theorem feas_push (g : Graph V E) (T : Finset V) (φ : V ↪ W) (z : E → ℚ)
    (hz : EJ.Feas g T z) : EJ.Feas (pushGraph g φ) (T.map φ) z := by
  refine ⟨hz.1,?_⟩
  intro S hs
  rw [cut_push]
  apply hz.2
  simpa [oddCut,card_push] using hs

theorem join_pull (g : Graph V E) (T : Finset V) (φ : V ↪ W) (J : Finset E)
    (hj : Join (pushGraph g φ) (T.map φ) J) : Join g T J := by
  intro S
  have h : pullSet φ (S.map φ) = S := by ext x; simp [pullSet]
  simpa [cut_push,card_push,h] using hj (S.map φ)
end Embedding

end PCTSP.RuntimeCompactTape
