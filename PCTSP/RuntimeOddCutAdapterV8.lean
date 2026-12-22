module

public import PCTSP.RuntimeOddCutSpecV8
public import PCTSP.ActiveJoinCoreV8

@[expose] public section

namespace PCTSP.RuntimeOddCut
open Finset WTAP.Frontier.Flow WTAP.Frontier.ParityCut
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
variable (g : PCTSP.Graph V E) (T : Finset V) (ht : Even T.card)
    (v : V ≃ Fin n) (k : E ≃ Fin m)

def unmask (s : List Bool) : Finset V :=
  univ.filter (fun a => s.getD (v a).val false)

@[simp] theorem unmask_mask (S : Finset V) : unmask v (mask v S) = S := by
  ext a
  simp only [unmask,mem_filter,mem_univ,true_and]
  rw [mask_get]
  simp

local instance (S : Finset V) : Decidable (PCTSP.oddCut T S) :=
  inferInstanceAs (Decidable (Odd (T ∩ S).card))

def decode (r : Row) : Option (ActiveJoin.Row T E) :=
  if r.1.1 then
    let S := unmask v r.2.2
    if h : PCTSP.oddCut T S then some (.cut S h) else none
  else if h : r.2.1 < m then
    let e := k.symm ⟨r.2.1,h⟩
    if r.1.2 then some (.upper e) else some (.lower e)
  else none

def sep (x : ActiveJoin.Point E) : Option (ActiveJoin.Row T E) :=
  (separate (pack g T ht v k x)).bind (decode T v k)

theorem sep_spec : ActiveJoin.Sep g T (sep g T ht v k) := by
  have classified (x : ActiveJoin.Point E) :
      (sep g T ht v k x = none ∧ ActiveJoin.Valid g T x) ∨
      (∃ r, sep g T ht v k x = some r ∧ ActiveJoin.eval g x r < 0) := by
    rcases separate_spec g T ht v k x with ⟨h,hb,hc⟩ | ⟨e,h,he⟩ | ⟨e,h,he⟩ | ⟨S,h,ho,hc⟩
    · left
      refine ⟨by simp [sep,h],?_⟩
      intro r
      cases r with
      | lower e => exact (hb e).1
      | upper e => exact sub_nonneg.mpr (hb e).2
      | cut S hs => exact sub_nonneg.mpr (hc S hs)
    · right
      exact ⟨.lower e,by simp [sep,h,decode],he⟩
    · right
      exact ⟨.upper e,by simp [sep,h,decode],sub_neg.mpr he⟩
    · right
      exact ⟨.cut S ho,by simp [sep,h,decode,ho],sub_neg.mpr hc⟩
  constructor
  · intro x h
    rcases classified x with ⟨_,hv⟩ | ⟨r,hr,_⟩
    · exact hv
    · rw [h] at hr; contradiction
  · intro x r h
    rcases classified x with ⟨hn,_⟩ | ⟨s,hs,hv⟩
    · rw [h] at hn; contradiction
    · rw [h] at hs
      cases hs
      exact hv

#print axioms sep_spec
end PCTSP.RuntimeOddCut
