module

public import PCTSP.RuntimeScanHistoryDefsV9
public import PCTSP.RuntimeScanAttachV9

@[expose] public section

/-! Correctness of backward replay of a chronological merger history. -/
namespace PCTSP.RuntimeScan
open Finset Model Scan Growth
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (g : Graph V E) (Q : Finset V)

variable {g Q}

theorem foldr_edges (ls : List (TypedMerge V E)) (s t : TypedState V E) (F : Finset E)
    (h1 : s.1 = t.1) (h2 : s.2.1 = t.2.1 ∪ F) :
    let a := ls.foldr (fun x u => typedVisit g u x) s
    let b := ls.foldr (fun x u => typedVisit g u x) t
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∪ F := by
  induction ls with
  | nil => exact ⟨h1,h2⟩
  | cons x ls ih =>
    obtain ⟨ha,hb⟩ := ih
    let a := ls.foldr (fun x u => typedVisit g u x) s
    let b := ls.foldr (fun x u => typedVisit g u x) t
    change (typedVisit g a x).1 = (typedVisit g b x).1 ∧
      (typedVisit g a x).2.1 = (typedVisit g b x).2.1 ∪ F
    change a.1 = b.1 at ha
    change a.2.1 = b.2.1 ∪ F at hb
    unfold typedVisit
    rw [ha]
    dsimp only
    by_cases hh : decide (Disjoint x.1.1 b.1) = decide (Disjoint x.1.2 b.1)
    · simp only [hh,ite_true,ha,hb,and_self]
    · simp only [hh,ite_false,hb,insert_union,and_self]

theorem replay_snoc_keep (ls : List (TypedMerge V E)) (R A B : Finset V) (e : E)
    (h : decide (Disjoint A R) = decide (Disjoint B R)) :
    typedReplay g (ls ++ [((A,B),e)]) R = typedReplay g ls R := by
  have hh : typedVisit g (R,∅,∅) ((A,B),e) = (R,∅,∅) := by
    unfold typedVisit
    dsimp only
    rw [if_pos h]
  simp only [typedReplay,List.foldr_append,List.foldr_cons,List.foldr_nil,hh]

theorem replay_snoc_attach (ls : List (TypedMerge V E)) (R A B : Finset V) (e : E)
    (h : decide (Disjoint A R) ≠ decide (Disjoint B R)) :
    (typedReplay g (ls ++ [((A,B),e)]) R).2.1 =
      insert e (typedReplay g ls (insert (if Disjoint A R then g.a e else g.b e) R)).2.1 := by
  let x := if Disjoint A R then g.a e else g.b e
  let s : TypedState V E := (insert x R,{e},if Disjoint A R then {e} else ∅)
  let t : TypedState V E := (insert x R,∅,∅)
  have he := (foldr_edges (g:=g) ls s t {e} rfl (by simp [s,t])).2
  have hh : typedVisit g (R,∅,∅) ((A,B),e) = s := by
    unfold typedVisit
    dsimp only
    rw [if_neg h]
    by_cases hd : Disjoint A R <;> simp [s,x,hd]
  simp only [typedReplay,List.foldr_append,List.foldr_cons,List.foldr_nil,hh]
  rw [he]
  simp [t,x,union_singleton]

theorem survivor_mem (f : Forest g Q) (R A : Finset V) (hA : A ∈ f.P) (x : V) (hx : x ∈ A) :
    x ∈ f.survivors R ↔ ¬ Disjoint A R := by
  unfold Forest.survivors
  constructor
  · intro hm
    obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hm
    have eq := f.unique _ hA _ hB x hx (Forest.live_sub _ _ hxB)
    subst B
    by_contra h
    simp [Forest.live,h] at hxB
  · intro h
    exact mem_biUnion.mpr ⟨A,hA,by simpa [Forest.live,h] using hx⟩

theorem survivors_merge {f f' : Forest g Q} {A B R X : Finset V}
    (hA : A ∈ f.P) (hB : B ∈ f.P) (hne : A ≠ B)
    (hP : f'.P = insert (A ∪ B) ((f.P.erase A).erase B))
    (hLA : Disjoint A X ↔ Disjoint (A ∪ B) R)
    (hLB : Disjoint B X ↔ Disjoint (A ∪ B) R)
    (hrest : ∀ C ∈ f.P, C ≠ A → C ≠ B → (Disjoint C X ↔ Disjoint C R)) :
    f.survivors X = f'.survivors R := by
  ext x
  obtain ⟨C,hC,hx⟩ := f.cover x
  rw [survivor_mem f X C hC x hx]
  by_cases h : C = A
  · subst C
    rw [survivor_mem f' R (A ∪ B) (by rw [hP]; simp) x (mem_union_left _ hx),hLA]
  · by_cases h' : C = B
    · subst C
      rw [survivor_mem f' R (A ∪ B) (by rw [hP]; simp) x (mem_union_right _ hx),hLB]
    · rw [survivor_mem f' R C (by rw [hP]; exact mem_insert_of_mem (mem_erase.mpr ⟨h',mem_erase.mpr ⟨h,hC⟩⟩)) x hx,hrest C hC h h']

theorem survivors_initial (f : Forest g Q) (R : Finset V) (hq : Q ⊆ R)
    (base : ∀ A ∈ f.P, A ⊆ Q ∨ A.card ≤ 1) :
    f.survivors R = R := by
  apply Subset.antisymm _ (f.retains R)
  intro x hx
  obtain ⟨A,hA,hxA⟩ := f.cover x
  have hn := (survivor_mem f R A hA x hxA).mp hx
  rcases base A hA with h|h
  · exact hq (h hxA)
  · by_contra hnR
    apply hn
    exact disjoint_left.mpr fun y hy hR => hnR ((card_le_one.mp h y hy x hxA) ▸ hR)

theorem survivors_keep {f f' : Forest g Q} {A B R : Finset V}
    (hA : A ∈ f.P) (hB : B ∈ f.P) (hne : A ≠ B)
    (hP : f'.P = insert (A ∪ B) ((f.P.erase A).erase B))
    (h : Disjoint A R ↔ Disjoint B R) :
    f.survivors R = f'.survivors R := by
  apply survivors_merge hA hB hne hP
  · rw [disjoint_union_left]
    exact ⟨fun hA => ⟨hA,h.mp hA⟩,And.left⟩
  · rw [disjoint_union_left]
    exact ⟨fun hB => ⟨h.mpr hB,hB⟩,And.right⟩
  · intros; rfl

theorem survivors_attach {f f' : Forest g Q} {A B R : Finset V} {x : V}
    (hA : A ∈ f.P) (hB : B ∈ f.P) (hne : A ≠ B)
    (hP : f'.P = insert (A ∪ B) ((f.P.erase A).erase B))
    (hx : x ∈ A) (hn : ¬ Disjoint B R) :
    f.survivors (insert x R) = f'.survivors R := by
  apply survivors_merge hA hB hne hP
  · rw [disjoint_union_left]
    exact ⟨fun h => False.elim (disjoint_left.mp h hx (mem_insert_self _ _)),
      fun h => False.elim (hn h.2)⟩
  · rw [disjoint_union_left]
    exact ⟨fun h => False.elim (hn (h.mono_right (subset_insert _ _))),
      fun h => False.elim (hn h.2)⟩
  · intro C hC hCA _
    have hxC : x ∉ C := fun h => disjoint_left.mp (f.disjoint hC hA hCA) h hx
    refine ⟨fun h => h.mono_right (subset_insert _ _),fun h => ?_⟩
    exact disjoint_left.mpr fun y hy hr => (mem_insert.mp hr).elim
      (fun he => hxC (he ▸ hy)) (fun hr => disjoint_left.mp h hy hr)

theorem replay_history {ls : List (TypedMerge V E)} {f : Forest g Q}
    (h : MergeHistory g Q ls f) (R : Finset V) (hq : Q ⊆ R) :
    (typedReplay g ls R).2.1 ⊆ f.D ∧
      ∃ head, Scan.Result g f.fam (f.survivors R) R (typedReplay g ls R).2.1 head := by
  induction h generalizing R with
  | initial f hD base =>
    rw [survivors_initial f R hq base]
    change (∅ : Finset E) ⊆ f.D ∧ ∃ head, Scan.Result g f.fam R R ∅ head
    refine ⟨empty_subset _,g.a,⟨⟨by simp,?_⟩,⟨by simp,by simp [Scan.Enters],by simp [Scan.Enters]⟩⟩⟩
    intro S hd x hx hxS
    exact False.elim (disjoint_left.mp hd hxS hx)
  | @snoc ls f f' h A B e hA hB hne ha hb hP hF hD ih =>
    by_cases hsame : Disjoint A R ↔ Disjoint B R
    · have hbool : decide (Disjoint A R) = decide (Disjoint B R) := Bool.eq_iff_iff.mpr (by simpa using hsame)
      rw [replay_snoc_keep ls R A B e hbool]
      obtain ⟨hs,hd,hr⟩ := ih R hq
      refine ⟨hs.trans ((subset_insert _ _).trans hD),hd,?_⟩
      rw [hF,← survivors_keep hA hB hne hP hsame]
      exact ⟨hr.rooted,guard_insert_region hA hB hs hr.guard⟩
    · by_cases hAR : Disjoint A R
      · have hBR : ¬ Disjoint B R := fun h => hsame ⟨fun _ => h,fun _ => hAR⟩
        have hbool : decide (Disjoint A R) ≠ decide (Disjoint B R) := by simp [hAR,hBR]
        rw [replay_snoc_attach ls R A B e hbool,if_pos hAR]
        let X := insert (g.a e) R
        obtain ⟨hs,hd,hr⟩ := ih X (hq.trans (subset_insert _ _))
        have hx := f.retains X (mem_insert_self (g.a e) R)
        have hy : g.b e ∈ f.survivors X :=
          (survivor_mem f X B hB _ hb).mpr (fun h => hBR (h.mono_right (subset_insert _ _)))
        obtain ⟨head',hr'⟩ := attach_global hA hB hne ha hb hAR (.inl ⟨rfl,rfl⟩) hx hy hs hr
        refine ⟨(insert_subset_insert _ hs).trans hD,head',?_⟩
        rw [hF,← survivors_attach hA hB hne hP ha hBR]
        exact hr'
      · have hBR : Disjoint B R := by
          by_contra hn
          exact hsame ⟨fun h => False.elim (hAR h),fun h => False.elim (hn h)⟩
        have hbool : decide (Disjoint A R) ≠ decide (Disjoint B R) := by simp [hAR,hBR]
        rw [replay_snoc_attach ls R A B e hbool,if_neg hAR]
        let X := insert (g.b e) R
        obtain ⟨hs,hd,hr⟩ := ih X (hq.trans (subset_insert _ _))
        have hx := f.retains X (mem_insert_self (g.b e) R)
        have hy : g.a e ∈ f.survivors X :=
          (survivor_mem f X A hA _ ha).mpr (fun h => hAR (h.mono_right (subset_insert _ _)))
        obtain ⟨head',hr'⟩ := attach_global hB hA hne.symm hb ha hBR (.inr ⟨rfl,rfl⟩) hx hy hs hr
        have hP' : f'.P = insert (B ∪ A) ((f.P.erase B).erase A) := by rw [hP,union_comm A B]; ext C; simp [and_left_comm]
        refine ⟨(insert_subset_insert _ hs).trans hD,head',?_⟩
        rw [hF,union_comm A B,← survivors_attach hB hA hne.symm hP' hb hAR]
        exact hr'

open WTAP.Frontier.Flow in
theorem scan_history {n m : ℕ} (v : V ≃ Fin n) (k : E ≃ Fin m)
    {ls : List (TypedMerge V E)} {f : Forest g Q}
    (h : MergeHistory g Q ls f) (R : Finset V) (hq : Q ⊆ R) :
    ∃ F ⊆ f.D, ∃ head,
      (scan (packInput g v k ls R)).2.1 = mask k F ∧
      Scan.Result g f.fam (f.survivors R) R F head := by
  obtain ⟨hs,head,hr⟩ := replay_history h R hq
  exact ⟨_,hs,head,by rw [scan_spec]; rfl,hr⟩

#print axioms replay_history
#print axioms scan_history
end PCTSP.RuntimeScan
