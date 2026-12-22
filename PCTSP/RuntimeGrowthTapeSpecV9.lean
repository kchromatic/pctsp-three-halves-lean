module

public import PCTSP.RuntimeGrowthTapeDefsV9
public import PCTSP.RuntimeGraphOpsSpecV9
public import PCTSP.RuntimeInputV9
public import PCTSP.GrowthCountV8

@[expose] public section

namespace PCTSP.RuntimeGrowthTape
open Finset Growth WTAP.Frontier.Flow PCTSP.RuntimeGraphOps
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)

def packInput (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ) : Input :=
  (((netPack g v e,mask v Q),flag),(values e c,values v β))
def packRow (s : Run g Q flag c β) (C : Finset V) : Row :=
  ((mask v C,decide (C ∈ s.f.P)),(s.p.elapsed C,(s.p.grow C,values v (s.p.pay C))))
def packState (s : Run g Q flag c β) (rs : List (Finset V)) (hs : List Merge) (done : Bool) : State :=
  ((rs.map (packRow v s),hs),done)
def packCurrent (s : Run g Q flag c β) (rs : List (Finset V)) (hs : List Merge) (done : Bool) : Current :=
  (packInput v e g Q flag c β,packState v s rs hs done)

theorem cross_pack (C : Finset V) (a : E) :
    cross (packInput v e g Q flag c β) (mask v C) (e a).val = decide (a ∈ g.cut C) := by
  simp only [cross,packInput,netPack_record,mask_get,Graph.cut,mem_filter,mem_univ,true_and]
  by_cases ha : g.a a ∈ C <;> by_cases hb : g.b a ∈ C <;> simp [ha,hb]

variable (s : Run g Q flag c β) (rs : List (Finset V)) (hs : List Merge) (done : Bool)
variable (hr : rs.toFinset = s.f.fam) (hn : rs.Nodup)

include hr hn in
theorem spent_pack (a : V) :
    spent (packCurrent v e s rs hs done) (v a).val = s.p.spent a := by
  simp only [spent,rows,packCurrent,packState,List.map_map,Function.comp_def,packRow,payment,values_get]
  rw [← List.sum_toFinset _ hn,hr,s.spent_fam]

include hr hn in
theorem load_pack (a : E) :
    load (packCurrent v e s rs hs done) (e a).val = s.p.load g a := by
  simp only [load,rows,packCurrent,packState,List.map_map,Function.comp_def,packRow,region,grow,cross_pack,
    decide_eq_true_eq]
  rw [← List.sum_toFinset _ hn,hr,s.load_fam]

include hr in
theorem separated_pack (a : E) :
    separated (packCurrent v e s rs hs done) (e a).val =
      decide (∃ C ∈ s.f.P, a ∈ g.cut C) := by
  apply Bool.eq_iff_iff.mpr
  simp only [separated,rows,packCurrent,packState,List.any_map,Function.comp_def,
    packRow,region,live,cross_pack,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨C,hC,hp,hcut⟩
    exact ⟨C,hp,hcut⟩
  · rintro ⟨C,hp,hcut⟩
    refine ⟨C,?_,hp,hcut⟩
    rw [← List.mem_toFinset,hr]
    exact s.f.top hp

def vertexOrder := (List.finRange N).map v.symm

theorem vertexOrder_complete (a : V) : a ∈ vertexOrder v := by
  exact List.mem_map.mpr ⟨v a,List.mem_finRange _,v.symm_apply_apply _⟩

include hr hn in
theorem payer_pack (C : Finset V) :
    payer (packCurrent v e s rs hs done) (packRow v s C) =
      (Growth.payer s (vertexOrder v) C).map (fun a => (v a).val) := by
  unfold payer Growth.payer vertexOrder
  have hh : List.range N = (List.finRange N).map (fun i => i.val) := by simp
  change ((List.range N).find? fun i => (mask v C).getD i false &&
    decide (spent (packCurrent v e s rs hs done) i < (values v β).getD i 0)) = _
  rw [hh,List.find?_map,List.find?_map,Option.map_map]
  have eq : ((fun i => (mask v C).getD i false &&
    decide (spent (packCurrent v e s rs hs done) i < (values v β).getD i 0)) ∘ Fin.val) =
      (Growth.eligible s C ∘ v.symm) := by
    funext a
    obtain ⟨b,rfl⟩ := v.surjective a
    change ((mask v C).getD (v b).val false && decide (spent (packCurrent v e s rs hs done) (v b).val < (values v β).getD (v b).val 0)) = Growth.eligible s C (v.symm (v b))
    rw [mask_get,spent_pack v e s rs hs done hr hn,values_get,v.symm_apply_apply]
    rfl
  rw [eq]
  congr 1
  funext a
  simp

end PCTSP.RuntimeGrowthTape
