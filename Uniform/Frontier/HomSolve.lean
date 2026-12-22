module

public import Uniform.Frontier.HomDecision
public import Uniform.Frontier.HomPruneSpec
public import Uniform.Frontier.HomRecoveryLinear
public import Uniform.Frontier.HomRecoveryMath

@[expose] public section


/-!
Decide and solve the normalized nonnegative kernel problem over signed
integer matrices. The success branch recovers an exact rational vector.
The failure branch rules out even a real solution.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

def answer (z : Data) : Bool × List ℚ :=
  if test z then (true,linear (prune test z)) else (false,[])

theorem answer_time : ComputableInPolyTime answer dataEnc (encProd encBool (encList encRat)) :=
  test_time.ite ((const true).prod (linear_time.comp (prune_time test_time))) (const (false,[]))

theorem answer_spec {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (cols : List I) (rows : List J) (M : I → J → ℤ)
    (hn : cols.Nodup) (hc : ∀ i, i ∈ cols) (hr : rows.Nodup) (hd : ∀ j, j ∈ rows) :
    (∃ q : I → ℚ, answer (encode cols rows M) = (true,cols.map q) ∧
      Normal M (Schedule.System.cast q)) ∨
    (answer (encode cols rows M) = (false,[]) ∧ ¬ ∃ x, Normal M x) := by
  classical
  have ht := test_spec cols rows M hn hc hr hd
  unfold answer
  split
  · next h =>
      obtain ⟨S,hS,hm,he⟩ := prune_spec cols rows M test_spec hn hc hr hd (ht.mp h)
      obtain ⟨x,hx,hxS,hu⟩ := recovery M S hS hm
      obtain ⟨hr',hd'⟩ := Prune.colsRows_enum cols rows hn hc hr hd
      obtain ⟨q,hq,hcast⟩ := linear_spec cols (Prune.colsRows rows cols)
        (restrict M S) hn hc hr' hd' x hxS hu
      exact Or.inl ⟨q,by rw [he,hq],by rwa [hcast]⟩
  · next h => exact Or.inr ⟨rfl,mt ht.mpr h⟩

#print axioms answer_time
#print axioms answer_spec
end WTAP.Frontier.Hom
