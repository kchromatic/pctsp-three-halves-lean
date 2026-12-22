module

public import PCTSP.RuntimeOddCutV8
public import PCTSP.Basic

@[expose] public section

/-! Relate the certified raw separator to the labelled PCTSP graph. -/
namespace PCTSP.RuntimeOddCut
open Finset WTAP.Frontier.Flow WTAP.Frontier.ParityCut
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
variable (g : PCTSP.Graph V E) (T : Finset V) (ht : Even T.card)
    (v : V ≃ Fin n) (k : E ≃ Fin m)

abbrev WGraph := WTAP.Local.Separation.Graph

def asWTAP : WGraph V E where
  ends e b := if b then g.b e else g.a e
  terminals := T
  even := ht

def pack (x : ℤ × (E → ℤ)) : Input :=
  ((encode (asWTAP g T ht) (fun _ => 0) v k, mask v T),(x.1,List.ofFn (x.2 ∘ k.symm)))

omit [Fintype V] [Fintype E] [DecidableEq E] in
@[simp] theorem pack_len (x : ℤ × (E → ℤ)) : (pack g T ht v k x).1.1.2.length = m := by
  simp [pack,encode]

omit [Fintype V] [Fintype E] [DecidableEq E] in
@[simp] theorem pack_get (x : ℤ × (E → ℤ)) (e : E) :
    (pack g T ht v k x).2.2.getD (k e).val 0 = x.2 e := by
  simp [pack,Function.comp_apply]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem reweight_pack (x : ℤ × (E → ℤ)) :
    reweight (pack g T ht v k x) = encode (asWTAP g T ht) (fun e => (x.2 e).toNat) v k := by
  unfold reweight
  rw [pack_len]
  congr 1
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  change ((record (encode (asWTAP g T ht) (fun _ => 0) v k) (k e).val).1,
    ((pack g T ht v k x).2.2.getD (k e).val 0).toNat) = _
  rw [pack_get]
  simp [record,encode]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem screen_none_box (x : ℤ × (E → ℤ))
    (h : screen (pack g T ht v k x) = none) : ∀ e, 0 ≤ x.2 e ∧ x.2 e ≤ x.1 := by
  intro e
  unfold screen at h
  have z := List.find?_eq_none.mp h (k e).val (by simp [pack_len])
  simpa [boxBad,pack_get, pack, Function.comp_apply,not_lt] using z

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem screen_some_box (x : ℤ × (E → ℤ)) (i : ℕ)
    (h : screen (pack g T ht v k x) = some i) :
    ∃ e, (k e).val = i ∧ (x.2 e < 0 ∨ x.1 < x.2 e) := by
  unfold screen at h
  have hi : i < m := by simpa [pack_len] using List.mem_of_find?_eq_some h
  let e := k.symm ⟨i,hi⟩
  have he : (k e).val = i := by simp [e]
  have hz := List.find?_some h
  rw [← he] at hz
  exact ⟨e,he,by simpa [boxBad,pack_get,pack,Function.comp_apply] using hz⟩

omit [Fintype V] [DecidableEq E] in
theorem crosses_iff (S : Finset V) (e : E) :
    (asWTAP g T ht).crosses S e ↔ e ∈ g.cut S := by
  simp [WTAP.Local.Separation.Graph.crosses,asWTAP,PCTSP.Graph.cut]
  tauto

omit [Fintype V] [DecidableEq E] in
theorem capacity_eq (x : E → ℤ) (hx : ∀ e, 0 ≤ x e) (S : Finset V) :
    ((asWTAP g T ht).intCapacity (fun e => (x e).toNat) S : ℤ) = ∑ e ∈ g.cut S, x e := by
  classical
  simp only [WTAP.Local.Separation.Graph.intCapacity, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rw [show (∑ e, if (asWTAP g T ht).crosses S e then (↑(x e).toNat : ℤ) else 0) = ∑ e ∈ g.cut S, x e by
    rw [← sum_filter]
    apply sum_congr _
    · intro e _; exact Int.toNat_of_nonneg (hx e)
    · ext e; simp [crosses_iff g T ht]]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem count_mask_zero : count (mask v T) = 0 ↔ T = ∅ := by
  constructor
  · intro h
    apply eq_empty_of_forall_notMem
    intro e he
    have hb : (mask v T).getD (v e).val false = true := by rw [mask_get]; exact decide_eq_true he
    have hm : (v e).val ∈ terminals (mask v T) := by
      simp only [terminals,List.mem_filter,List.mem_range,hb,and_true]
      simp [mask]
    unfold count at h
    have hz : terminals (mask v T) = [] := List.eq_nil_of_length_eq_zero h
    simp [hz] at hm
  · rintro rfl
    unfold count terminals
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have hn : i < n := by simpa [mask] using List.mem_range.mp hi
    obtain ⟨e,he⟩ := v.surjective ⟨i,hn⟩
    rw [← show (v e).val = i from congrArg Fin.val he,mask_get]
    simp

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem nonempty_has_odd (h : T.Nonempty) : ∃ S, PCTSP.oddCut T S := by
  obtain ⟨e,he⟩ := h
  exact ⟨{e},by simp [PCTSP.oddCut,he]⟩

/-- Complete interpretation of the actual encoded output. -/
theorem separate_spec (x : ℤ × (E → ℤ)) :
    let p := pack g T ht v k x
    let r := separate p
    (r = none ∧ (∀ e, 0 ≤ x.2 e ∧ x.2 e ≤ x.1) ∧
      (∀ S, PCTSP.oddCut T S → x.1 ≤ ∑ e ∈ g.cut S, x.2 e)) ∨
    (∃ e, r = some ((false,false),(k e).val,[]) ∧ x.2 e < 0) ∨
    (∃ e, r = some ((false,true),(k e).val,[]) ∧ x.1 < x.2 e) ∨
    (∃ S, r = some ((true,false),0,mask v S) ∧ PCTSP.oddCut T S ∧
      (∑ e ∈ g.cut S, x.2 e) < x.1) := by
  dsimp only
  cases hs : screen (pack g T ht v k x) with
  | some i =>
    obtain ⟨e,he,hbad⟩ := screen_some_box g T ht v k x i hs
    subst i
    by_cases h : x.2 e < 0
    · right; left
      refine ⟨e,?_,h⟩
      simp only [separate,hs,Option.isSome_some,ite_true,Option.getD_some,boxRow,pack_get,h,
        decide_true,Bool.not_true]
    · right; right; left
      refine ⟨e,?_,hbad.resolve_left h⟩
      simp only [separate,hs,Option.isSome_some,ite_true,Option.getD_some,boxRow,pack_get,h,
        decide_false,Bool.not_false]
  | none =>
    have hb := screen_none_box g T ht v k x hs
    by_cases hem : T = ∅
    · left
      have he := (count_mask_zero (T := T) v).2 hem
      refine ⟨?_,hb,?_⟩
      · simp only [separate,hs,Option.isSome_none,Bool.false_eq_true,ite_false,finish, show (pack g T ht v k x).1.2 = mask v T from rfl,he,ite_true]
      · intro S hS
        simp [PCTSP.oddCut,hem] at hS
    · have hne := Finset.ne_empty_iff_nonempty.mp hem
      have hcount : count (mask v T) ≠ 0 := fun h => hem ((count_mask_zero (T := T) v).1 h)
      obtain ⟨S,hS,ha⟩ := answer_spec (asWTAP g T ht) (fun e => (x.2 e).toNat) v k
        (nonempty_has_odd T hne)
      have hmin : minimum (pack g T ht v k x) =
          ((asWTAP g T ht).intCapacity (fun e => (x.2 e).toNat) S,mask v S) := by
        unfold minimum
        rw [reweight_pack]
        exact ha
      have cap := capacity_eq g T ht x.2 (fun e => (hb e).1) S
      by_cases hlt : (∑ e ∈ g.cut S, x.2 e) < x.1
      · right; right; right
        refine ⟨S,?_,hS.1,hlt⟩
        simp only [separate,hs,Option.isSome_none,Bool.false_eq_true,ite_false,finish,
          show (pack g T ht v k x).1.2 = mask v T from rfl,hcount,hmin,show (pack g T ht v k x).2.1 = x.1 from rfl,
          cap,hlt,ite_true]
      · left
        refine ⟨?_,hb,?_⟩
        · simp only [separate,hs,Option.isSome_none,Bool.false_eq_true,ite_false,finish,
            show (pack g T ht v k x).1.2 = mask v T from rfl,hcount,hmin,show (pack g T ht v k x).2.1 = x.1 from rfl,
            cap,hlt,ite_false]
        · intro U hU
          have hle : ((asWTAP g T ht).intCapacity (fun e => (x.2 e).toNat) S : ℤ) ≤
              ((asWTAP g T ht).intCapacity (fun e => (x.2 e).toNat) U : ℤ) := by
            exact_mod_cast hS.2 U hU
          rw [cap,capacity_eq g T ht x.2 (fun e => (hb e).1) U] at hle
          exact (le_of_not_gt hlt).trans hle

#print axioms separate_spec
end PCTSP.RuntimeOddCut
