module

public import PCTSP.RuntimeOddCutAdapterV8
public import PCTSP.RuntimeKernelBridgeV8
public import PCTSP.ActiveJoinInputV8

@[expose] public section

namespace PCTSP.RuntimeJoin
open Finset PCTSP.Model ActiveJoin
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]

/-- Supply actual native odd-cut and kernel functions, not oracle arguments. -/
def run (g : Graph V E) (T : Finset V) (ht : Even T.card)
    (vl : V ≃ Fin n) (el : E ≃ Fin m) (K : WTAP.Frontier.Active.KernelBound)
    (c z : E → ℚ) (B : ℕ) (order : List E) : Option (Solution T E) :=
  ActiveJoin.run g (RuntimeOddCut.sep g T ht vl el) (RuntimeKernel.typedKernel g el.symm)
    c z (RuntimeKernel.lossBound K m) B (RuntimeKernel.lossWidth K m) order

theorem run_spec (g : Graph V E) (T : Finset V) (ht : Even T.card)
    (vl : V ≃ Fin n) (el : E ≃ Fin m) (K : WTAP.Frontier.Active.KernelBound)
    (c z : E → ℚ) (B : ℕ) (order : List E) (hc : ∀ e, 0 ≤ c e)
    (hz : EJ.Feas g T z) (hb : ∀ e, Growth.InputBits B (z e))
    (hn : order.Nodup) (he : ∀ e, e ∈ order) :
    ∃ a, run g T ht vl el K c z B order = some a ∧
      Join g T a.join ∧ cost c (ind a.join) ≤ cost c z ∧
      a.history.visits.length = Fintype.card E+1 ∧
      a.history.calls+a.pruneCalls ≤ Fintype.card E*(fuel (Fintype.card E)
        (B*Fintype.card E) (RuntimeKernel.lossWidth K m)+2) ∧
      ∀ y ∈ a.history.visits,
      y.1.natAbs ≤ 2^(B*Fintype.card E+Fintype.card E*RuntimeKernel.lossWidth K m) ∧
        ∀ e, (y.2 e).natAbs ≤ 2^(B*Fintype.card E+Fintype.card E*RuntimeKernel.lossWidth K m) := by
  exact ActiveJoin.run_spec (RuntimeOddCut.sep_spec g T ht vl el)
    (RuntimeKernel.lossBound_pos K m) (RuntimeKernel.lossBound_width K m)
    (RuntimeKernel.typed_kernel_spec K el.symm) hc hz hb order hn he

#print axioms run_spec
end PCTSP.RuntimeJoin
