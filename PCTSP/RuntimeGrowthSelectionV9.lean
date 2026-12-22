module

public import PCTSP.RuntimeGrowthTapeDefsV9

@[expose] public section

namespace PCTSP.RuntimeGrowthTape

/-- The selected tape event is the earliest row attaining the minimum
duration; this is exactly the tie convention in the typed growth. -/
theorem choose_spec (rs : List Event) (a : Event) :
    choose rs = some a ↔
      (∀ b ∈ rs, a.2 ≤ b.2) ∧
      ∃ front back, rs = front ++ a :: back ∧
        ∀ b ∈ front, a.2 < b.2 := by
  unfold choose
  rw [List.find?_eq_some_iff_append]
  simp only [Bool.not_eq_true', List.any_eq_false,
    not_lt, Bool.not_not, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h,front,back,eq,early⟩
    refine ⟨h,front,back,eq,?_⟩
    intro b hb
    obtain ⟨c,hc,hlt⟩ := early b hb
    exact lt_of_le_of_lt (h c hc) hlt
  · rintro ⟨h,front,back,eq,early⟩
    refine ⟨h,front,back,eq,?_⟩
    intro b hb
    exact ⟨a,by simp [eq],early b hb⟩

/-- For an already materialized event list, the native scan implements
the same earliest-minimum rule as the manuscript's ordered event scan. -/
theorem choose_eq_scan (rs : List Event) :
    choose rs = ((Growth.Next.scan (fun a : Event => some a.2) rs).1).map Prod.fst := by
  cases h : (Growth.Next.scan (fun a : Event => some a.2) rs).1 with
  | none =>
    have hn := (Growth.Next.none_iff (fun a : Event => some a.2) rs).mp h
    cases rs with
    | nil => rfl
    | cons a rs => exact False.elim (Option.some_ne_none _ (hn a (by simp)))
  | some e =>
    obtain ⟨hit,min,front,back,he,early⟩ := Growth.Next.first_min (fun a : Event => some a.2) rs h
    have hh : e.1.2 = e.2 := Option.some.inj hit
    simp only [Option.map_some]
    apply (choose_spec _ _).mpr
    refine ⟨fun b hb => hh.symm ▸ min b hb b.2 rfl,front,back,he,?_⟩
    intro b hb
    rw [hh]
    exact early b hb b.2 rfl

end PCTSP.RuntimeGrowthTape
