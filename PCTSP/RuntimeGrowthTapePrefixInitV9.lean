module

public import PCTSP.RuntimeGrowthTapeInitialV9
public import PCTSP.RuntimeGrowthTapePrefixV9

@[expose] public section

namespace PCTSP.RuntimeGrowthTape
open Finset Growth WTAP.Frontier.Flow PCTSP.RuntimeGraphOps
open RuntimeScan (TypedMerge MergeHistory packMerge)
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)
variable (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ)
variable (base : Q.Nonempty) (hc : ∀ a, 0 ≤ c a) (hb : ∀ a, 0 ≤ β a)

def initialPrefix : Prefix g Q flag c β := by
  let u := ExecutableGrowthV8.State.initial g Q flag c β base hc hb
  refine ⟨u.val, 0, .start u.val.run u.property, initialRoster v Q,
    initialRoster_family (v := v) g Q flag c β base hc hb, initialRoster_nodup v Q,
    [], ?_, by simp, by simpa using (initial_forest_empty g Q flag c β base hc hb).symm⟩
  apply MergeHistory.initial
  · exact initial_forest_empty g Q flag c β base hc hb
  intro A hA
  change A ∈ insert Q ((univ \ Q).image fun a => ({a} : Finset V)) at hA
  rcases mem_insert.mp hA with rfl|hA
  · exact Or.inl (Subset.refl _)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
  exact Or.inr (by simp)

theorem initialPrefix_encode :
    initial (packInput v e g Q flag c β) =
      (initialPrefix (v := v) g Q flag c β base hc hb).encode v e false := by
  exact initial_pack (v := v) (k := e) g Q flag c β base hc hb

@[simp] theorem initialPrefix_i : (initialPrefix (v := v) g Q flag c β base hc hb).i = 0 := rfl
@[simp] theorem initialPrefix_ls : (initialPrefix (v := v) g Q flag c β base hc hb).ls = [] := rfl

#print axioms initialPrefix_encode
end PCTSP.RuntimeGrowthTape
