module

public import PCTSP.RuntimeGrowthTapeSpecV9
public import PCTSP.RuntimeGrowthTapeSizeV9

@[expose] public section

namespace PCTSP.RuntimeGrowthTape
open Finset Growth WTAP.Frontier.Flow PCTSP.RuntimeGraphOps
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)
local notation "inp" => packInput v e g Q flag c β

@[simp] theorem n_packInput : n inp = N := rfl
@[simp] theorem m_packInput : m inp = M := by simp [m,packInput]

theorem packInput_bits_cost (a : E) :
    InputBits (inputEnc inp).length (c a) := by
  apply raw_input_bits
  left
  exact List.mem_ofFn.mpr ⟨e a,by simp⟩

theorem packInput_bits_budget (a : V) :
    InputBits (inputEnc inp).length (β a) := by
  apply raw_input_bits
  right
  exact List.mem_ofFn.mpr ⟨v a,by simp⟩

theorem rawWidth_packInput (b : ℕ) :
    rawWidth inp b = ExecutableGrowthV8.bitWidth V E b := by
  have hn := (Fintype.card_congr v).trans (Fintype.card_fin N)
  have he := (Fintype.card_congr e).trans (Fintype.card_fin M)
  simp [rawWidth,ExecutableGrowthV8.bitWidth,hn,he]

/-- Every typed trace prefix embeds within the executable guard, with no
separate assumption about rational bit sizes. The only history conditions
are the actual log's length and the lengths of its masks and edge IDs. -/
theorem packState_size {i : ℕ} (s : Run g Q flag c β) (trail : Trail i s)
    (rs : List (Finset V)) (hs : List Merge) (done : Bool)
    (hr : rs.toFinset = s.f.fam) (hn : rs.Nodup)
    (hlog : hs.length ≤ 2*N+1)
    (hm : ∀ r ∈ hs, r.1.1.length = N ∧ r.1.2.length = N ∧ r.2 < M) :
    (stateEnc (packState v s rs hs done)).length ≤ cap inp := by
  have hc : ∀ a, InputBits (inputEnc inp).length (c a) := packInput_bits_cost v e
  have hb : ∀ a, InputBits (inputEnc inp).length (β a) := packInput_bits_budget v e
  have hw := (ExecutableGrowthV8.trail_inputBits trail hc hb).1
  have hcard := (Fintype.card_congr v).trans (Fintype.card_fin N)
  have hsize := s.f.sizes.1
  rw [hcard] at hsize
  apply state_size_bound inp (packState v s rs hs done) (inputEnc inp).length le_rfl
  · simp only [rows,packState,List.length_map,n_packInput]
    have hlen : rs.length = s.f.fam.card := by rw [← hr,List.toFinset_card_of_nodup hn]
    omega
  · simpa [log,packState] using hlog
  · intro r hr
    simp only [rows,packState,List.mem_map] at hr
    obtain ⟨C,hC,rfl⟩ := hr
    change (mask v C).length = n inp ∧ (values v (s.p.pay C)).length = n inp ∧
      InputBits (rawWidth inp (inputEnc inp).length) (s.p.elapsed C) ∧
      InputBits (rawWidth inp (inputEnc inp).length) (s.p.grow C) ∧
      ∀ q ∈ values v (s.p.pay C), InputBits (rawWidth inp (inputEnc inp).length) q
    rw [rawWidth_packInput v e]
    refine ⟨by simp [mask],by simp,(hw C).1,(hw C).2.1,?_⟩
    intro q hq
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hq
    exact (hw C).2.2 (v.symm a)
  · simpa [log,packState] using hm

/-- Hence an ordinary raw step that refines a typed trace prefix cannot
be suppressed by the size guard. -/
theorem guardedStep_pack {i : ℕ} (a : State) (s : Run g Q flag c β) (trail : Trail i s)
    (rs : List (Finset V)) (hs : List Merge) (done : Bool)
    (hr : rs.toFinset = s.f.fam) (hn : rs.Nodup) (hlog : hs.length ≤ 2*N+1)
    (hm : ∀ r ∈ hs, r.1.1.length = N ∧ r.1.2.length = N ∧ r.2 < M)
    (eq : step (inp,a) = packState v s rs hs done) :
    guardedStep inp a = packState v s rs hs done := by
  unfold guardedStep
  dsimp only
  rw [eq,ite_eq_left (packState_size v e s trail rs hs done hr hn hlog hm)]

#print axioms packState_size
#print axioms guardedStep_pack
end PCTSP.RuntimeGrowthTape
