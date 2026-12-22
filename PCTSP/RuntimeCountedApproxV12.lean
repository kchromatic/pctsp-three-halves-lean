module

public import PCTSP.RuntimeLPFreeCountedV12

@[expose] public section

namespace PCTSP.RuntimeLPFree.Counted
open ExecutableGrowthV8.Counted Model
set_option maxHeartbeats 1500000

/-- Counted implementation of the actual LP-free baseline; correctness of
the returned walk and the uniform combinatorial operation cap concern
the same function, not merely two existentially chosen algorithms. -/
theorem native_counted_three_halves :
    ∃ (opt : Optimizer) (f : Input → Work Output) (C e K d A b : ℕ),
      ∀ p (hp : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p hp) →
        (f p).val = RuntimeLPFree.run opt p ∧
        RuntimePipeline.Correct p hp (f p).val (3/2) ∧
        (f p).steps ≤ fullCap C e K d A b (RuntimeInputV9.n p) (RuntimeInputV9.m p) := by
  obtain ⟨opt,f,C,e,K,d,A,b,hc,h⟩ := native_full_counted
  refine ⟨opt,f,C,e,K,d,A,b,?_⟩
  intro p hp conn
  obtain ⟨he,hb⟩ := h p hp conn
  exact ⟨he,by rw [he]; exact RuntimeLPFree.run_spec p hp hc conn,hb⟩

#print axioms native_counted_three_halves
end PCTSP.RuntimeLPFree.Counted
