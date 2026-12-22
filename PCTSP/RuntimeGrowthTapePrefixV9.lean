module

public import PCTSP.RuntimeGrowthTapeGuardV9
public import PCTSP.RuntimeGrowthTapeEventSpecV9
public import PCTSP.RuntimeScanHistoryDefsV9

@[expose] public section

namespace PCTSP.RuntimeGrowthTape
open Finset Growth WTAP.Frontier.Flow PCTSP.RuntimeGraphOps
open RuntimeScan (TypedMerge MergeHistory packMerge)
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)

structure Prefix (g : Graph V E) (Q : Finset V) (flag : Bool) (c : E → ℚ) (β : V → ℚ) where
  u : ExecutableGrowthV8.State g Q flag c β
  i : ℕ
  trail : Trail i u.run
  rs : List (Finset V)
  fam : rs.toFinset = u.run.f.fam
  nodup : rs.Nodup
  ls : List (TypedMerge V E)
  history : MergeHistory g Q ls u.run.f
  log_count : ls.length ≤ i
  log_edges : (ls.map Prod.snd).toFinset = u.run.f.D

def Prefix.encode (p : Prefix g Q flag c β) (done : Bool) : State :=
  packState v p.u.run p.rs (p.ls.map (packMerge v e)) done

theorem Prefix.encode_size (p : Prefix g Q flag c β) (done : Bool) :
    (stateEnc (p.encode v e done)).length ≤ cap (packInput v e g Q flag c β) := by
  apply packState_size v e p.u.run p.trail p.rs _ done p.fam p.nodup
  · have hc := p.trail.count
    have hl := p.log_count
    have hcard := (Fintype.card_congr v).trans (Fintype.card_fin N)
    rw [hcard] at hc
    simp only [List.length_map]
    omega
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact ⟨by simp [packMerge],by simp [packMerge],(e a.2).isLt⟩
theorem Prefix.guard (p : Prefix g Q flag c β) (done : Bool) (z : State)
    (h : step (packInput v e g Q flag c β,z) = p.encode v e done) :
    guardedStep (packInput v e g Q flag c β) z = p.encode v e done := by
  unfold guardedStep
  dsimp only
  rw [h,ite_eq_left (p.encode_size v e done)]

theorem Prefix.stop_step (p : Prefix g Q flag c β) :
    guardedStep (packInput v e g Q flag c β) (p.encode v e true) = p.encode v e true := by
  apply p.guard
  simp [step,Prefix.encode,packState]

/-- The selected edge IDs are exactly the edges of the retained forest. -/
theorem Prefix.log_edge_iff (p : Prefix g Q flag c β) (a : E) :
    (∃ h ∈ p.ls.map (packMerge v e), h.2 = (e a).val) ↔ a ∈ p.u.run.f.D := by
  rw [← p.log_edges]
  simp only [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨h,⟨j,hj,rfl⟩,he⟩
    exact ⟨j,hj,e.injective (Fin.ext he)⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨packMerge v e j,⟨j,hj,rfl⟩,rfl⟩

/-- Accounting equality needed by the first/second rooted scans. -/
def FinishedMatch (p : Prefix g Q flag c β) (f : Finished g Q flag c β) : Prop :=
  f.elapsed = p.u.run.p.elapsed ∧ f.grow = p.u.run.p.grow ∧
  f.pay = p.u.run.p.pay ∧ f.f = p.u.run.f

end PCTSP.RuntimeGrowthTape
