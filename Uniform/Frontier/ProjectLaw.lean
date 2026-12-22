module

public import Uniform.Frontier.Project

@[expose] public section


/-!
The actual list of distinct masks is a bijective ordering of the support
of Law.project. This identifies the packed result even when the map on
labels is many-to-one or misses some original links.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time Finset
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]
    {lab : Fin (Fintype.card X) ≃ X} {D : Law X} {t : Data}

theorem View.projected (v : View lab D t) (dst : Fin (Fintype.card Y) ≃ Y) (f : X → Y) :
    Nonempty (View dst (D.project f) (project (fibers lab dst f) t)) := by
  let a := fun i => (v.order i).val.image f
  let ss := (List.ofFn a).dedup
  have mem (s) : s ∈ ss ↔ s ∈ (D.project f).support := by
    rw [projected_mem]
    simp only [ss,List.mem_dedup,List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,(v.order i).property,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨i,hi⟩ := v.order.surjective ⟨b,hb⟩
      exact ⟨i,by simp [a,hi]⟩
  let p (i : Fin ss.length) : ↥(D.project f).support :=
    ⟨ss.get i,(mem _).mp (List.get_mem ss i)⟩
  have bij : Function.Bijective p := by
    refine ⟨fun i j h => List.nodup_iff_injective_get.mp (List.nodup_dedup _)
      (congrArg Subtype.val h),?_⟩
    intro s
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem _).mpr s.property)
    exact ⟨i,Subtype.ext hi⟩
  let g := imageMask (fibers lab dst f)
  have he : t.1.map g = (List.ofFn a).map (mask dst) := by
    rw [v.keys,List.map_ofFn,List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    exact image_eq _ _ _ _
  have uniq : (t.1.map g).dedup = ss.map (mask dst) := by
    rw [he,List.dedup_map_of_injective (mask_inj dst)]
  let e := Equiv.ofBijective p bij
  refine View.of_order e ?_ ?_ ?_
  · change (t.1.map g).dedup = List.ofFn fun i => mask dst (ss.get i)
    simp [uniq]
  · change ((t.1.map g).dedup.map _).length = ss.length
    rw [uniq,List.length_map,List.length_map]
  · intro i
    change (((t.1.map g).dedup.map (massAt (t.1.map g,t.2))).getD i.val 0 : ℝ) =
      (D.project f).p (ss.get i)
    rw [uniq,List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_map]
    exact v.projected_mass dst f _

theorem project_packed {d : ℕ} {a : Tape} (p : Packed lab D d a)
    (dst : Fin (Fintype.card Y) ≃ Y) (f : X → Y) :
    ∃ b, Packed dst (D.project f) b
      (serialize (project (fibers lab dst f) (read (Fintype.card X) a))) := by
  obtain ⟨v⟩ := read_view p
  obtain ⟨u⟩ := v.projected dst f
  exact ⟨_,u.packed⟩

#print axioms project_packed
end
end WTAP.Frontier.Codec
