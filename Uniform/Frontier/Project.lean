module

public import Uniform.Frontier.Transducer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

@[expose] public section


/-!
Project the distribution on pieces to original links. Within one atom
each purchased link occurs once, even when several of its pieces occur.
Across atoms coalesce equal masks and sum their full rational weights.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time Finset

def imageMask (rs : List Tape) (k : Tape) := rs.map fun r => !Masks.miss r k

def massAt (t : Data) (k : Tape) := Masks.chance (fun a => decide (a = k)) t

def merge (t : Data) : Data := (t.1.dedup,t.1.dedup.map (massAt t))

def project (rs : List Tape) (t : Data) : Data :=
  merge (t.1.map (imageMask rs),t.2)

open scoped Classical
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]
    {lab : Fin (Fintype.card X) ≃ X} {D : Law X} {t : Data}

theorem mask_inj (lab : Fin (Fintype.card X) ≃ X) : Function.Injective (mask lab) := by
  intro s t h
  ext x
  obtain ⟨i,rfl⟩ := lab.surjective x
  simpa using congrFun (List.ofFn_injective h) i

def fibers (lab : Fin (Fintype.card X) ≃ X) (dst : Fin (Fintype.card Y) ≃ Y) (f : X → Y) :=
  rows lab (fun x => {f x}) dst

theorem image_eq (lab : Fin (Fintype.card X) ≃ X) (dst : Fin (Fintype.card Y) ≃ Y)
    (f : X → Y) (s : Finset X) :
    imageMask (fibers lab dst f) (mask lab s) = mask dst (s.image f) := by
  rw [imageMask,fibers,rows,List.map_ofFn,show mask dst (s.image f) =
    List.ofFn (fun j => decide (dst j ∈ s.image f)) from rfl]
  apply congrArg List.ofFn
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,Bool.not_eq_true',hit,decide_eq_true_eq]
  simp only [covered,mem_singleton,mem_image]
  exact ⟨fun ⟨x,h,e⟩ => ⟨x,h,e.symm⟩,fun ⟨x,h,e⟩ => ⟨x,h,e.symm⟩⟩

theorem projected_mem (f : X → Y) (s : Finset Y) :
    s ∈ (D.project f).support ↔ ∃ a ∈ D.support, a.image f = s := by
  rw [mem_support,Law.project]
  constructor
  · intro h
    by_contra hn
    apply h.not_ge
    apply sum_nonpos
    intro a _
    split
    next he => exact le_of_not_gt fun hp => hn ⟨a,mem_support.mpr hp,he⟩
    next => exact le_rfl
  · rintro ⟨a,ha,he⟩
    apply sum_pos'
    · intro x _
      split
      · exact D.nonneg _
      · exact le_rfl
    · exact ⟨a,mem_univ _,by rw [ite_eq_left he]; exact mem_support.mp ha⟩

theorem View.projected_mass (v : View lab D t) (dst : Fin (Fintype.card Y) ≃ Y)
    (f : X → Y) (s : Finset Y) :
    (massAt (t.1.map (imageMask (fibers lab dst f)),t.2) (mask dst s) : ℝ) =
      (D.project f).p s := by
  let g := imageMask (fibers lab dst f)
  have eq : massAt (t.1.map g,t.2) (mask dst s) =
      Masks.chance (fun k => decide (g k = mask dst s)) t := by
    unfold massAt Masks.chance
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have h := (List.mem_range.mp hj).trans_eq v.valid.dim
    rw [List.getD_eq_getElem _ _ (show j < (t.1.map g).length by simpa using h),
      List.getElem_map,List.getD_eq_getElem _ _ h]
  rw [eq,v.chance]
  simp only [g,image_eq,(mask_inj dst).eq_iff,decide_eq_true_eq,Law.project]

#print axioms View.projected_mass
end
end WTAP.Frontier.Codec
