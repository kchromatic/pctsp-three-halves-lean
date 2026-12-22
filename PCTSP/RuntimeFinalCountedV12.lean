module

public import PCTSP.RuntimeFinalSpecV9
public import PCTSP.RuntimeGrowthTapeSizeV9
public import PCTSP.RuntimeCodecWorkV12
public import PCTSP.RuntimeBoundedMachineV12

@[expose] public section

/-! The final scan, restoration and Euler traversal have a weight-free
tape. Its bounded machine replay therefore has a combinatorial step
bound. -/
namespace PCTSP.RuntimeFinal
open Turing.MultiTapeTM WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset RuntimeGraphOps Model ExecutableGrowthV8.Counted RuntimeCodecWork Cslib.Encoding
set_option maxHeartbeats 1500000

def netCap (n m : ℕ) := 2*n+m*(2*(6*n+3)+1)+2
def logCap (n m : ℕ) := (2*n+1)*(2*(18*n+3+m)+1)
def masksCap (n : ℕ) := (2*n+1)*(6*n+1)
def finalCap (n m : ℕ) := 32*(netCap n m + logCap n m + masksCap n+n+m+1)

theorem final_net_bits {V E : Type} {n m : ℕ} (g : Graph V E)
    (v : V ≃ Fin n) (k : E ≃ Fin m) :
    (netEnc (netPack g v k)).length ≤ netCap n m := by
  have h : ∀ a ∈ (netPack g v k).2, (edgeEnc a).length ≤ 6*n+3 := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have h₁ := (v (g.a (k.symm i))).isLt
    have h₂ := (v (g.b (k.symm i))).isLt
    have h₀ : (encNat 0).length = 0 := rfl
    simp only [edgeEnc,length_encProd,encUnary_apply,List.length_replicate,h₀]
    omega
  have hh := length_encList_le edgeEnc (netPack g v k).2 (b := 6*n+3) h
  have hm : (netPack g v k).2.length = m := by simp [netPack]
  rw [hm] at hh
  simp only [netEnc,length_encProd,netPack_n,encUnary_apply,List.length_replicate,netCap]
  omega

theorem final_log_bits {log : List RuntimeScan.Merge} {n m : ℕ}
    (hlen : log.length ≤ 2*n+1)
    (hs : ∀ r ∈ log, r.1.1.length = n ∧ r.1.2.length = n ∧ r.2 < m) :
    (encList RuntimeScan.mergeEnc log).length ≤ logCap n m := by
  have h := length_encList_le RuntimeScan.mergeEnc log (b := 18*n+3+m) (by
    intro r hr
    exact RuntimeGrowthTape.merge_length_bound r n m (hs r hr).1 (hs r hr).2.1 (hs r hr).2.2)
  exact h.trans (Nat.mul_le_mul_right _ hlen)

theorem final_masks_bits {V : Type} [DecidableEq V] {n : ℕ} (v : V ≃ Fin n)
    (sets : List (Finset V)) (hlen : sets.length ≤ 2*n+1) :
    (encList maskEnc (sets.map (mask v))).length ≤ masksCap n := by
  have h := length_encList_le maskEnc (sets.map (mask v)) (b := 3*n) (by
    intro a ha
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp ha
    rw [RuntimeGrowthTape.mask_length_enc,mask_length])
  simp only [List.length_map] at h
  unfold masksCap
  nlinarith only [h,Nat.mul_le_mul_right (6*n+1) hlen]

theorem pack_tape_bound {V E : Type} [DecidableEq V] [DecidableEq E] {n m : ℕ}
    (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (r : V) (K : Finset V) (B J : Finset E)
    (log : List RuntimeScan.Merge) (frozen parts : List (Finset V))
    (hlog : log.length ≤ 2*n+1) (hf : frozen.length ≤ 2*n+1) (hp : parts.length ≤ 2*n+1)
    (hs : ∀ a ∈ log, a.1.1.length = n ∧ a.1.2.length = n ∧ a.2 < m) :
    (inputEnc (pack g v k r K B J log frozen parts)).length ≤ finalCap n m := by
  have hn := final_net_bits g v k
  have hl := final_log_bits hlog hs
  have hf' := final_masks_bits v frozen hf
  have hp' := final_masks_bits v parts hp
  have hr := (v r).isLt
  simp only [inputEnc,pack,length_encProd,encUnary_apply,List.length_replicate,RuntimeGrowthTape.mask_length_enc,mask_length]
  simp only [netEnc,length_encProd,encUnary_apply,List.length_replicate] at hn
  unfold finalCap
  omega



theorem finalCap_poly : PolyBounded (fun z : ℕ × ℕ => z.1+z.2) (fun z => finalCap z.1 z.2) := by
  let size := fun z : ℕ × ℕ => z.1+z.2
  have hn : PolyBounded size Prod.fst := PolyBounded.self.mono (by intro z; exact Nat.le_add_right _ _)
  have hm : PolyBounded size Prod.snd := PolyBounded.self.mono (by intro z; exact Nat.le_add_left _ _)
  have hc (a : ℕ) : PolyBounded size (fun _ => a) := .const a
  have hnet := (((hc 2).mul hn).add (hm.mul
    (((hc 2).mul (((hc 6).mul hn).add (hc 3))).add (hc 1)))).add (hc 2)
  have hlog := (((hc 2).mul hn).add (hc 1)).mul
    (((hc 2).mul ((((hc 18).mul hn).add (hc 3)).add hm)).add (hc 1))
  have hmasks := (((hc 2).mul hn).add (hc 1)).mul (((hc 6).mul hn).add (hc 1))
  exact (hc 32).mul (((((hnet.add hlog).add hmasks).add hn).add hm).add (hc 1))

theorem finalWorkCap_poly (C e : ℕ) :
    PolyBounded (fun z : ℕ × ℕ => z.1+z.2)
      (fun z => C*(finalCap z.1 z.2+1)^e+C*(finalCap z.1 z.2+1)) :=
  ((PolyBounded.const C).mul ((finalCap_poly.add (.const 1)).pow e)).add
    ((PolyBounded.const C).mul (finalCap_poly.add (.const 1)))

#print axioms pack_tape_bound
#print axioms finalWorkCap_poly
end PCTSP.RuntimeFinal
