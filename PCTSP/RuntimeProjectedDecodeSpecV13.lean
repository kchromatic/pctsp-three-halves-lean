module

public import PCTSP.RuntimeProjectedDecodeV13

@[expose] public section

/-! Mask-level refinement of the perturbation, binary support extraction,
and reconstruction by testing fundamental cuts of the free forest. -/
namespace PCTSP.RuntimeProjected
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
open RuntimeDirection (Params paramsEnc)
open ProjectedBoxV12
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

open RuntimeDiscountedOptimize (costScale costScale_pos score_on_grid)
open TieBreaking
open Finset Model
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (T : Finset V) (D : Finset E) (R : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
local notation "a₀" => RuntimeDirection.pack g v k T D R l w
local notation "U₀" => R.toFinset

local notation "idx" => (fun e => Fin.val (k e))
local notation "ℓ₁" => TieBreaking.length D idx m (costScale a₀) l
local notation "w₁" => toll m (costScale a₀) w

theorem labels : Numbering D idx m :=
  ⟨fun e _ => (k e).isLt,fun _ _ _ _ h => k.injective (Fin.ext h)⟩

theorem edge_count : edges a₀ = m := netPack_length g v k

theorem perturb_pack : perturb a₀ = RuntimeDirection.pack g v k T D R ℓ₁ w₁ := by
  have he : (List.range (edges a₀)).map (pertEdge a₀) = values k ℓ₁ := by
    rw [edge_count]
    apply WTAP.Frontier.Codec.tabulate
    intro i
    obtain ⟨e,rfl⟩ := k.surjective i
    rw [k.symm_apply_apply]
    simp only [pertEdge,factor,RuntimeDirection.pack,edges,netPack_length,values_get,mask_get,
      decide_eq_true_eq,TieBreaking.length]
    by_cases h : e ∈ D <;> simp [h]
  have hw : (R.map w).map (fun q => factor a₀ * q) = R.map w₁ := by
    rw [List.map_map,factor,edge_count]
    rfl
  rw [perturb,he]
  change RuntimeStrong.replaceWeights a₀ (values k ℓ₁,(R.map w).map _) = _
  rw [hw]
  rfl

theorem integral_tolls (C : Finset V) (hC : C ∈ U₀) : ∃ z : ℤ, w₁ C = z := by
  have hs := (WTAP.Frontier.scale_spec (values k l ++ R.map w)).2.2
  obtain ⟨z,hz⟩ := hs (w C) (List.mem_append_right _ (List.mem_map.mpr ⟨C,List.mem_toFinset.mp hC,rfl⟩))
  have hz' : (costScale a₀ : ℚ) * w C = z := hz
  refine ⟨((2^m : ℕ) : ℤ)*z,?_⟩
  rw [toll,mul_assoc,hz',Int.cast_mul,Int.cast_natCast]

theorem exterior_pack (q : ℕ) :
    exterior a₀ q = mask k (bits D idx m q) := by
  unfold exterior
  rw [edge_count]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  rw [k.symm_apply_apply]
  simp only [RuntimeDirection.pack,mask_get]
  simp [bits]

variable (vs : List V) (es : List E) (hv : ∀ u, u ∈ vs) (he : ∀ e, e ∈ es)
include hv he in
theorem fill_pack (O : Finset E) :
    fill a₀ (mask k O) = mask k (O ∪ D.filter fun e =>
      (O ∩ g.cut (shore g D vs es e)).card % 2 ≠ (T ∩ shore g D vs es e).card % 2) := by
  have h : (List.range (edges a₀)).map (restoreAt a₀ (mask k O)) =
      mask k (D.filter fun e =>
        (O ∩ g.cut (shore g D vs es e)).card % 2 ≠ (T ∩ shore g D vs es e).card % 2) := by
    rw [edge_count]
    apply WTAP.Frontier.Codec.tabulate
    intro i
    obtain ⟨e,rfl⟩ := k.surjective i
    rw [k.symm_apply_apply]
    simp only [restoreAt,RuntimeDirection.pack,mask_get,RuntimeRestore.edgeSide_mask g v k vs es hv he,
      cutMask_mask,maskAnd_mask,maskCount_mask]
    simp [mem_filter]
    rfl
  rw [fill,h,maskOr_mask]

include hv he in
theorem decode_pack (q : ℕ) :
    decode a₀ q = mask k (recover g D idx m T vs es q) := by
  have h : (bits D idx m q ∪ D) \ D = bits D idx m q := by
    ext e
    by_cases hd : e ∈ D <;> simp [bits,hd]
  rw [decode,exterior_pack,fill_pack g v k T D R l w vs es hv he]
  simp only [recover,Recovery.complete,h]

end PCTSP.RuntimeProjected
