module

public import Uniform.Frontier.Serialize
public import Uniform.Frontier.Masks

@[expose] public section


/-!
Comparison of Boolean statistics of the rational table with the
original real-valued marginal and miss probabilities of a WTAP Law.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time Finset
open scoped Classical
noncomputable section

variable {X E : Type} [Fintype X] {lab : Fin (Fintype.card X) ≃ X}
    {D : Law X} {t : Data}

theorem View.valid (v : View lab D t) : Compress.Valid t :=
  ⟨v.len.trans v.card.symm,v.total,v.positive⟩

theorem View.chance (v : View lab D t) (f : Tape → Bool) :
    (Masks.chance f t : ℝ) = ∑ s, if f (mask lab s) then D.p s else 0 := by
  unfold Masks.chance
  rw [v.len,tabulate (g := fun j : Fin D.support.card =>
    if f (mask lab (v.order j).val) then t.2.getD j.val 0 else 0) (fun j => by rw [v.key j]),
    List.sum_ofFn,Rat.cast_sum]
  refine Eq.trans ?_ (sum_support D v.order (fun s => if f (mask lab s) then D.p s else 0)
    (fun s h => by simp [h]))
  apply sum_congr rfl
  intro i _
  split
  · exact v.weight i
  · exact Rat.cast_zero

theorem View.marg (v : View lab D t) (i : Fin (Fintype.card X)) :
    (Masks.chance (fun k => k.getD i.val false) t : ℝ) = D.marg (lab i) := by
  rw [v.chance,Law.marg]
  apply sum_congr rfl
  intro s _
  simp [mask]

def incidence (lab : Fin (Fintype.card X) ≃ X) (path : X → Finset E) (e : E) : Tape :=
  List.ofFn fun i => decide (e ∈ path (lab i))

theorem hit (lab : Fin (Fintype.card X) ≃ X) (path : X → Finset E) (e : E) (s : Finset X) :
    Masks.miss (incidence lab path e) (mask lab s) = false ↔ covered path s e := by
  rw [Masks.hit_iff]
  constructor
  · rintro ⟨j,hj,hk⟩
    obtain ⟨h,a⟩ := List.getElem?_eq_some_iff.mp hj
    obtain ⟨_,b⟩ := List.getElem?_eq_some_iff.mp hk
    simp only [incidence,mask,List.getElem_ofFn,decide_eq_true_eq] at a b
    exact ⟨_,b,a⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨i,rfl⟩ := lab.surjective x
    exact ⟨i.val,by simp [incidence,he],by simp [mask,hx]⟩

theorem View.miss (v : View lab D t) (path : X → Finset E) (e : E) :
    (Masks.chance (Masks.miss (incidence lab path e)) t : ℝ) = D.miss path e := by
  rw [v.chance,Law.miss]
  apply sum_congr rfl
  intro s _
  by_cases hs : covered path s e
  · simp [hs,(hit lab path e s).mpr hs]
  · have h := mt (hit lab path e s).mp hs
    simp [hs,show Masks.miss (incidence lab path e) (mask lab s) = true by simpa using h]

def rows [Fintype E] (lab : Fin (Fintype.card X) ≃ X) (path : X → Finset E)
    (edges : Fin (Fintype.card E) ≃ E) : List Tape :=
  List.ofFn fun i => incidence lab path (edges i)

theorem rows_sized [Fintype E] (lab : Fin (Fintype.card X) ≃ X)
    (path : X → Finset E) (edges : Fin (Fintype.card E) ≃ E) :
    Masks.Sized (Fintype.card X) (rows lab path edges) := by
  intro k hk
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hk
  simp [incidence]

#print axioms View.marg
#print axioms View.miss
end
end WTAP.Frontier.Codec
