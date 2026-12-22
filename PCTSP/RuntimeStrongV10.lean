module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeLPFreeSpecV10
public import PCTSP.RuntimeDirectionSpecV9
public import PCTSP.RuntimeGraphBitsV9
public import PCTSP.WeightReductionV6
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow

@[expose] public section

/-! Native interface to Appendix A.3's Frank--Tardos reduction.  The
weight reduction itself is an explicit external contract, not an axiom
or a claim of an implemented algorithm. We certify the post-compression
bit-time bound, the semantic transport, and the unchanged graph tape. -/
namespace PCTSP.RuntimeStrong
open Finset Model WeightReduction
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

abbrev Params := RuntimeDirection.Params
abbrev paramsEnc := RuntimeDirection.paramsEnc
abbrev Result := Bool × Mask
abbrev resultEnc := encProd encBool maskEnc
abbrev Weights := List ℚ × List ℚ
abbrev weightsEnc := ratPairEnc

def weights (p : Params) : Weights := p.1.2.2

def replaceWeights (p : Params) (a : Weights) : Params :=
  ((p.1.1,(p.1.2.1,a)),p.2)

def n (p : Params) := p.2.1.1
def m (p : Params) := p.2.1.2.length
def s (p : Params) := p.2.2.length

/-- The conservative polynomial width covers the usual Frank--Tardos
magnitude bound 2^(4d^3) · N^(d(d+2)), where d=m+s and
N=d(m+1)+1. Neither exponent depends on the weight values. -/
def width (m s : ℕ) := 4*(m+s)^3 + ((m+s)*(m+1)+1)*(m+s)*(m+s+2)+1

def bound (n m s : ℕ) :=
  16*n + 12*m + (4*m+2*s)*(2*(3*width m s+6)+1) +
  2*m*(2*(6*n+3)+1) + s*(6*n+1)+12

def budget (p : Params) := bound (n p) (m p) (s p)

/-- Strictly more than the maximum compressed coefficient from the
usual Frank--Tardos magnitude bound. This is purely arithmetic. -/
theorem magnitude_width (m s : ℕ) :
    2^(4*(m+s)^3) * ((m+s)*(m+1)+1)^((m+s)*(m+s+2)) < (2:ℕ)^(width m s) := by
  let d := m+s
  let N := d*(m+1)+1
  have h : N ≤ (2:ℕ)^N := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow : N^(d*(d+2)) ≤ (2:ℕ)^(N*(d*(d+2))) := by
    rw [pow_mul (2:ℕ) N]
    exact Nat.pow_le_pow_left h _
  calc
    _ ≤ 2^(4*d^3) * (2:ℕ)^(N*(d*(d+2))) := Nat.mul_le_mul_left _ hpow
    _ = (2:ℕ)^(4*d^3 + N*(d*(d+2))) := by rw [pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold width N d; rw [Nat.mul_assoc ((m+s)*(m+1)+1)]; omega)

variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ} (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (T : Finset V) (D : Finset E) (regions : List (Finset V))
variable (l : E → ℚ) (w : Finset V → ℚ)
local notation "p" => RuntimeDirection.pack g v k T D regions l w

@[simp] theorem n_pack : n p = nv := rfl
@[simp] theorem m_pack : m p = ne := by simp [m,RuntimeDirection.pack]
@[simp] theorem s_pack : s p = regions.length := by simp [s,RuntimeDirection.pack]
@[simp] theorem weights_pack : weights p = (values k l, regions.map w) := rfl

theorem replaceWeights_pack (l' : E → ℚ) (w' : Finset V → ℚ) :
    replaceWeights p (values k l', regions.map w') =
      RuntimeDirection.pack g v k T D regions l' w' := rfl

private theorem netPack_bits : (netEnc (netPack g v k)).length ≤ 2*nv + ne*(2*(6*nv+3)+1)+2 := by
  have h : ∀ a ∈ (netPack g v k).2, (edgeEnc a).length ≤ 6*nv+3 := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have h₁ := (v (g.a (k.symm i))).isLt
    have h₂ := (v (g.b (k.symm i))).isLt
    have h₀ : (encNat 0).length = 0 := rfl
    simp only [edgeEnc,length_encProd,encUnary_apply,List.length_replicate,h₀]
    omega
  have hh := length_encList_le edgeEnc (netPack g v k).2 (b := 6*nv+3) h
  simp only [netPack_length] at hh
  simp only [netEnc,length_encProd,netPack_n,encUnary_apply,List.length_replicate]
  omega

/-- A graph with small integral costs/tolls has a literal packed tape
of polynomial combinatorial length; graph IDs and masks are accounted. -/
theorem pack_bits (hl : ∀ e, Growth.InputBits (width ne regions.length) (l e))
    (hw : ∀ C ∈ regions, Growth.InputBits (width ne regions.length) (w C)) :
    (paramsEnc p).length ≤ budget p := by
  have hT : (maskEnc (mask v T)).length = 3*nv := by rw [mask_bits,mask_length]
  have hD : (maskEnc (mask k D)).length = 3*ne := by rw [mask_bits,mask_length]
  have hl' := values_bits k l hl
  have hw' := ratList_bits (regions.map w) (b:=width ne regions.length) (by
    intro q hq
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hq
    exact hw C hC)
  have hr := masks_bits (regions.map (mask v)) (n:=nv) (by
    intro q hq
    obtain ⟨C,_,rfl⟩ := List.mem_map.mp hq
    rw [mask_length])
  have hg := netPack_bits g v k
  simp only [List.length_map] at hr hw'
  unfold budget
  rw [n_pack,m_pack,s_pack]
  simp only [paramsEnc, RuntimeDirection.paramsEnc,RuntimeDirection.auxEnc,
    RuntimeDirection.graphDataEnc,RuntimeDirection.pack, length_encProd,hT,hD]
  change _ ≤ _
  simp only [netPack_n,encUnary_apply,List.length_replicate]
  simp only [netEnc,length_encProd,netPack_n,encUnary_apply,List.length_replicate] at hg
  unfold bound
  nlinarith only [hl',hw',hr,hg]

/-- Sign preservation and polynomial bit width are separated from the
Frank--Tardos algorithm claimed to produce them. A raw compressor may
return any weight arrays satisfying this typed contract. -/
def Reduced (a : Weights) : Prop :=
  ∃ (l' : E → ℚ) (w' : Finset V → ℚ),
    a = (values k l',regions.map w') ∧
    WeightReduction.Preserves regions.toFinset l l' w w' ∧
    (∀ e, (l' e).den = 1 ∧ Growth.InputBits (width ne regions.length) (l' e)) ∧
    (∀ C ∈ regions, (w' C).den = 1 ∧ Growth.InputBits (width ne regions.length) (w' C))

/-- The compressed instance has the same topology, support, zero lengths,
sign/nonnegativity constraints and optimal edge sets. -/
theorem preserve (a : Weights) (ha : Reduced k regions l w a)
    (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ regions.toFinset, 0 ≤ w C)
    (hf : Contraction.FreeInterior g regions.toFinset l) :
    ∃ (l' : E → ℚ) (w' : Finset V → ℚ),
      replaceWeights p a = RuntimeDirection.pack g v k T D regions l' w' ∧
      (∀ e, 0 ≤ l' e) ∧ (∀ C ∈ regions.toFinset, 0 ≤ w' C) ∧
      (∀ e, l' e = 0 ↔ l e = 0) ∧ Contraction.FreeInterior g regions.toFinset l' ∧
      ∀ J, Best g T l regions.toFinset w J ↔ Best g T l' regions.toFinset w' J := by
  obtain ⟨l',w',rfl,hp,_,_⟩ := ha
  have hsign := signs hp
  exact ⟨l',w',rfl,fun e => (hsign.1 e).1.mp (hl e),
    fun C hC => (hsign.2 C hC).1.mp (hw C hC),fun e => (hsign.1 e).2.symm,
    free_inside hp hf,fun J => best_iff hp⟩

/-- Compressed tape length, independent of the magnitudes of the
original rational weights. -/
theorem reduced_bits (a : Weights) (ha : Reduced k regions l w a) :
    (paramsEnc (replaceWeights p a)).length ≤ budget p := by
  obtain ⟨l',w',rfl,_,hl,hw⟩ := ha
  have hh := pack_bits g v k T D regions l' w' (fun e => (hl e).2) (fun C h => (hw C h).2)
  simpa only [replaceWeights_pack,n_pack,m_pack,s_pack,budget] using hh

/-- Abstract exact solver interface: native result matches a minimum
inclusion-minimal join on the given reduced instance. No solver called
inside this assertion is postulated as a Lean axiom. -/
def Exact (solve : Params → Result) : Prop :=
  ∀ (V E : Type) [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    {nv ne : ℕ} (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
    (T : Finset V) (D : Finset E) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ),
    Even T.card → regions.Nodup →
    (∀ C ∈ regions.toFinset, C.Nonempty ∧ Disjoint T C ∧
      ∀ A ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C) →
    Connected g → (∀ e, 0 ≤ l e) → (∀ C ∈ regions.toFinset, 0 ≤ w C) →
    (∀ e ∈ D, l e = 0) → Contraction.FreeInterior g regions.toFinset l →
    ∃ J, solve (RuntimeDirection.pack g v k T D regions l w) = (true,mask k J) ∧
      Best g T l regions.toFinset w J ∧ Minimal g T J

def run (reduce : Params → Weights) (solve : Params → Result) (q : Params) :=
  solve (replaceWeights q (reduce q))

end PCTSP.RuntimeStrong

namespace PCTSP.RuntimeStrong
open Finset Model WeightReduction
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

/-- The input to Frank--Tardos is just the threshold and the two
concatenable lists of weights. Splitting the single output vector back
into these two lists is part of the interface. -/
abbrev FTInput := ℕ × Weights
abbrev ftInputEnc := encProd encUnary weightsEnc
abbrev Tests := List ℤ × List ℤ

def ftMagnitude (d N : ℕ) : ℕ := 2^(4*d^3)*N^(d*(d+2))
def ftNorm (z : Tests) : ℕ := (z.1.map Int.natAbs).sum+(z.2.map Int.natAbs).sum
def ftDot (a : Weights) (z : Tests) : ℚ :=
  (List.zipWith (fun q (t : ℤ) => q*(t:ℚ)) a.1 z.1).sum+
    (List.zipWith (fun q (t : ℤ) => q*(t:ℚ)) a.2 z.2).sum

/-- Standard Frank--Tardos sign/magnitude theorem, expressed for an
external algorithm on the concatenated vector, with two list blocks.
A separate machine-time premise is used when certifying bit time. -/
def FTCorrect (F : FTInput → Weights) : Prop :=
  ∀ (N : ℕ) (xs : Weights), 0 < N →
    let ys := F (N,xs)
    ys.1.length = xs.1.length ∧ ys.2.length = xs.2.length ∧
    (∀ q, q ∈ ys.1 ∨ q ∈ ys.2 → q.den = 1 ∧ q.num.natAbs ≤ ftMagnitude (xs.1.length+xs.2.length) N) ∧
    ∀ z : Tests, z.1.length = xs.1.length → z.2.length = xs.2.length → ftNorm z < N →
      (ftDot xs z ≤ 0 ↔ ftDot ys z ≤ 0) ∧ (0 ≤ ftDot xs z ↔ 0 ≤ ftDot ys z)

def ftInput (q : Params) : FTInput :=
  ((m q + s q)*(m q+1)+1,weights q)

def reduce (F : FTInput → Weights) (q : Params) : Weights := F (ftInput q)

theorem m_time : ComputableInPolyTime m paramsEnc encUnary := by
  exact ((length_list edgeEnc).comp ((snd _ _).fst'.snd'))

theorem s_time : ComputableInPolyTime s paramsEnc encUnary := by
  exact ((length_list maskEnc).comp ((snd _ _).snd'))

theorem ftInput_time : ComputableInPolyTime ftInput paramsEnc ftInputEnc :=
  (unary_add' (unary_mul' (unary_add' m_time s_time) (unary_add' m_time (const 1))) (const 1)).prod
    ((fst _ _).snd'.snd')

theorem reduce_time {F : FTInput → Weights} (h : ComputableInPolyTime F ftInputEnc weightsEnc) :
    ComputableInPolyTime (reduce F) paramsEnc weightsEnc := h.comp ftInput_time

theorem replaceWeights_time : ComputableInPolyTime (fun x : Params × Weights => replaceWeights x.1 x.2)
    (encProd paramsEnc weightsEnc) paramsEnc := by
  let x := fst paramsEnc weightsEnc
  exact (x.fst'.fst'.prod (x.fst'.snd'.fst'.prod (snd _ _))).prod x.snd'

theorem run_time {F : FTInput → Weights} {solve : Params → Result}
    (hF : ComputableInPolyTime F ftInputEnc weightsEnc)
    (hS : ComputableInPolyTime solve paramsEnc resultEnc) :
    ComputableInPolyTime (run (reduce F) solve) paramsEnc resultEnc :=
  hS.comp (replaceWeights_time.comp ((id' (encIn := paramsEnc)).prod (reduce_time hF)))

variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ} (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (T : Finset V) (D : Finset E) (regions : List (Finset V))
variable (l : E → ℚ) (w : Finset V → ℚ)
local notation "p" => RuntimeDirection.pack g v k T D regions l w

private def tests (a : E → ℤ) (d : Finset V → ℤ) : Tests :=
  (List.ofFn (a ∘ k.symm),regions.map d)

private theorem ftNorm_eq (a : E → ℤ) (d : Finset V → ℤ) (hr : regions.Nodup) :
    ftNorm (tests k regions a d) = testNorm regions.toFinset a d := by
  unfold ftNorm tests testNorm
  simp only [List.map_ofFn,List.sum_ofFn,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ hr]
  congr 1
  exact (Fintype.sum_equiv k (fun e => (a e).natAbs) _ (by simp)).symm

private theorem ftDot_eq (a : E → ℤ) (d : Finset V → ℤ) (hr : regions.Nodup) :
    ftDot (values k l,regions.map w) (tests k regions a d) = dot l regions.toFinset w a d := by
  unfold ftDot tests dot
  simp only [List.zipWith_map,List.zipWith_self]
  rw [← List.sum_toFinset _ hr]
  congr 1
  change (List.zipWith _ (List.ofFn (l ∘ k.symm)) (List.ofFn (a ∘ k.symm))).sum = _
  rw [List.ofFn_eq_map,List.ofFn_eq_map,List.zipWith_map,List.zipWith_self,← List.ofFn_eq_map,List.sum_ofFn]
  exact (Fintype.sum_equiv k (fun e => l e * (a e : ℚ)) _ (by simp)).symm

/-- Reindex the output of the standard concatenated-vector theorem
back to the edge labels and distinct region masks. -/
theorem reduce_reduced {F : FTInput → Weights} (hF : FTCorrect F) (hr : regions.Nodup) :
    Reduced k regions l w (reduce F p) := by
  let M := (ne+regions.length)*(ne+1)+1
  let q := F (M,(values k l,regions.map w))
  have heq : reduce F p = q := by
    unfold reduce q ftInput M
    rw [m_pack,s_pack,weights_pack]
  obtain ⟨hle,hlr,hmag,hsign⟩ := hF M (values k l,regions.map w) (by unfold M; omega)
  change q.1.length = (values k l).length at hle
  change q.2.length = (regions.map w).length at hlr
  rw [values_length] at hle
  rw [List.length_map] at hlr
  let l' : E → ℚ := fun e => q.1.getD (k e).val 0
  let w' : Finset V → ℚ := fun C => q.2.getD (regions.idxOf C) 0
  have hq : q = (values k l',regions.map w') := by
    apply Prod.ext
    · apply List.ext_getElem
      · rwa [values_length]
      · intro i hi hj
        rw [show (values k l')[i] = l' (k.symm ⟨i,by omega⟩) from List.getElem_ofFn ..]
        unfold l'
        rw [k.apply_symm_apply]
        exact (List.getD_eq_getElem _ _ hi).symm
    · apply List.ext_getElem
      · rwa [List.length_map]
      · intro i hi hj
        rw [List.getElem_map]
        unfold w'
        have hidx : regions.idxOf regions[i] = i := List.get_idxOf hr ⟨i,by simpa using hj⟩
        rw [hidx,List.getD_eq_getElem _ _ hi]
  have hm : ftMagnitude ((values k l).length+(regions.map w).length) M < (2:ℕ)^(width ne regions.length) := by
    rw [values_length,List.length_map]
    exact magnitude_width ne regions.length
  have hcoord (x : ℚ) (hx : x ∈ q.1 ∨ x ∈ q.2) : x.den = 1 ∧ Growth.InputBits (width ne regions.length) x := by
    have hh := hmag x hx
    refine ⟨hh.1,hh.2.trans_lt hm,?_⟩
    rw [hh.1]
    exact one_lt_pow₀ (by decide) (by unfold width; omega)
  refine ⟨l',w',heq.trans hq,?_,?_,?_⟩
  · intro a d hnorm
    have hh := hsign (tests k regions a d) (by simp [tests]) (by simp [tests]) (by
      rw [ftNorm_eq k regions a d hr]
      have hn : Fintype.card E = ne := by simpa using Fintype.card_congr k
      have hs := List.toFinset_card_of_nodup hr
      unfold threshold at hnorm
      rwa [hn,hs] at hnorm)
    change (ftDot (values k l,regions.map w) _ ≤ 0 ↔ ftDot q _ ≤ 0) ∧
      (0 ≤ ftDot (values k l,regions.map w) _ ↔ 0 ≤ ftDot q _) at hh
    rw [hq,ftDot_eq k regions l w a d hr,ftDot_eq k regions l' w' a d hr] at hh
    exact hh
  · intro e
    apply hcoord
    left
    unfold l'
    rw [List.getD_eq_getElem _ _ (by rw [hle]; exact (k e).isLt)]
    exact List.getElem_mem _
  · intro C hC
    apply hcoord
    right
    unfold w'
    rw [List.getD_eq_getElem _ _ (by rw [hlr]; exact List.idxOf_lt_length_of_mem hC)]
    exact List.getElem_mem _

end PCTSP.RuntimeStrong

namespace PCTSP.RuntimeStrong
open Finset Model WeightReduction
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeGraphOps
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

/-- The subroutine receives precisely the bounded tape, not the large
original weights. It has polynomial bit time in combinatorial size on
this domain, regardless of the initial coefficient magnitudes. -/
abbrev Compressed := {q : Params // (paramsEnc q).length ≤ budget q}
abbrev compressedEnc : Compressed ↪ List Bool := (Function.Embedding.subtype _).trans paramsEnc

theorem compressed_machine {solve : Params → Result}
    (hS : ComputableInPolyTime solve paramsEnc resultEnc) :
    ∃ d : ℕ, ComputableInOWithOutput (fun q : Compressed => solve q.1) compressedEnc resultEnc
      (fun q => (budget q.1+1)^d) (fun q => (budget q.1+1)^d) := by
  obtain ⟨d,h⟩ := hS.exists_computableInO_pow
  have hh := h.of_encIn_eq (fun q : Compressed => q.val) (by intro; rfl : ∀ q : Compressed, paramsEnc q.val = compressedEnc q)
  exact ⟨d,hh.mono_le
    (fun q => Nat.pow_le_pow_left (Nat.add_le_add_right q.2 1) d)
    (fun q => Nat.pow_le_pow_left (Nat.add_le_add_right q.2 1) d)⟩

variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ} (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (T : Finset V) (D : Finset E) (regions : List (Finset V))
variable (l : E → ℚ) (w : Finset V → ℚ)
local notation "p" => RuntimeDirection.pack g v k T D regions l w

/-- The exact compressed tape really is in the independently bounded
machine domain, not merely an existential small representation. -/
theorem reduce_small {F : FTInput → Weights} (hF : FTCorrect F) (hr : regions.Nodup) :
    (paramsEnc (replaceWeights p (reduce F p))).length ≤ budget (replaceWeights p (reduce F p)) := by
  have h := reduced_bits g v k T D regions l w _ (reduce_reduced g v k T D regions l w hF hr)
  exact h

/-- Correctness of the actual compressed solver for the original
weights. All premises about the graph are unchanged; the designated
zero forest edges remain zero. -/
theorem run_spec {F : FTInput → Weights} {solve : Params → Result}
    (hF : FTCorrect F) (hS : Exact solve)
    (ht : Even T.card) (hr : regions.Nodup)
    (hR : ∀ C ∈ regions.toFinset, C.Nonempty ∧ Disjoint T C ∧
      ∀ A ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C)
    (hconn : Connected g) (hl : ∀ e, 0 ≤ l e) (hw : ∀ C ∈ regions.toFinset, 0 ≤ w C)
    (hl0 : ∀ e ∈ D, l e = 0) (hf : Contraction.FreeInterior g regions.toFinset l) :
    ∃ J, run (reduce F) solve p = (true,mask k J) ∧
      Best g T l regions.toFinset w J ∧ Minimal g T J := by
  obtain ⟨l',w',hpack,hl',hw',hzero,hf',hb⟩ :=
    preserve g v k T D regions l w _ (reduce_reduced g v k T D regions l w hF hr) hl hw hf
  obtain ⟨J,hraw,hbest,hmin⟩ := hS V E g v k T D regions l' w' ht hr hR hconn hl' hw'
    (fun e he => (hzero e).mpr (hl0 e he)) hf'
  exact ⟨J,by unfold run; rw [hpack]; exact hraw,(hb J).mpr hbest,hmin⟩

/-- Transport the exact LP-free optimizer contract itself. Note the
subtlety: sign preservation compares integral joins, not fractional
vectors. To handle fractional comparators, return to the original
rounding theorem (with its unchanged free interiors). -/
theorem lpFreeCorrect {F : FTInput → Weights} {solve : Params → Result}
    (hF : FTCorrect F) (hS : RuntimeLPFree.OptimizerCorrect solve) :
    RuntimeLPFree.OptimizerCorrect (run (reduce F) solve) := by
  intro V E _ _ _ _ nv ne g v k T regions l w R f ht hfam hq hT hl0 hl hw hr hz
  have hf : Contraction.FreeInterior g regions.toFinset l := f.free hfam hq hl0
  obtain ⟨l',w',hpack,hl',hw',hzero,_,hb⟩ :=
    preserve g v k T f.D regions l w _ (reduce_reduced g v k T f.D regions l w hF hr) hl hw hf
  obtain ⟨J,hraw,hj,hm,hcost⟩ := hS g v k T regions l' w' f ht hfam hq hT
    (fun e he => (hzero e).mpr (hl0 e he)) hl' hw' hr hz
  have hbest' : Best g T l' regions.toFinset w' J := by
    refine ⟨hj,fun H hH => ?_⟩
    have hH' := Interpolation.admissible_ind hH
    exact hcost (ind H) ⟨fun e => (hH'.1 e).1,hH'.2⟩
  have hbest := (hb J).mpr hbest'
  have hlam : ∀ A ∈ regions.toFinset, ∀ C ∈ regions.toFinset, A ⊆ C ∨ C ⊆ A ∨ Disjoint A C :=
    fun A hA C hC => f.laminar A (hfam hA) C (hfam hC)
  refine ⟨J,by unfold run; rw [hpack]; exact hraw,hj,hm,?_⟩
  intro z hz
  exact TwinStep.best_le_fractional hlam hT hf hl hw hbest hz

#print axioms reduce_reduced
#print axioms compressed_machine
#print axioms lpFreeCorrect
#print axioms run_time
end PCTSP.RuntimeStrong

namespace PCTSP.RuntimeStrong
open Finset Model WeightReduction
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

theorem width_mono (m : ℕ) {s t : ℕ} (h : s ≤ t) : width m s ≤ width m t := by
  unfold width
  gcongr

theorem bound_mono (n m : ℕ) {s t : ℕ} (h : s ≤ t) : bound n m s ≤ bound n m t := by
  unfold bound
  gcongr
  exact width_mono m h

variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ} (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (T : Finset V) (regions : List (Finset V)) (l : E → ℚ) (w : Finset V → ℚ)
variable {R : Finset V} (f : Growth.Forest g R)

/-- For the actual active list, the bound is only a polynomial in the
vertex and edge counts because the merger family has at most 2n sets. -/
theorem region_bound (v : V ≃ Fin nv) (hr : regions.Nodup) (hs : regions.toFinset ⊆ f.fam) :
    regions.length ≤ 2*nv := by
  have hh := f.sizes.1
  have hv := (Fintype.card_congr v).trans (Fintype.card_fin nv)
  rw [hv] at hh
  have hcard := card_le_card hs
  rw [List.toFinset_card_of_nodup hr] at hcard
  omega

theorem compressed_tape_bound {F : FTInput → Weights} (hF : FTCorrect F)
    (hr : regions.Nodup) (hs : regions.toFinset ⊆ f.fam) :
    let p := RuntimeDirection.pack g v k T f.D regions l w
    (paramsEnc (replaceWeights p (reduce F p))).length ≤ bound nv ne (2*nv) := by
  have h := reduced_bits g v k T f.D regions l w _ (reduce_reduced g v k T f.D regions l w hF hr)
  have hc := region_bound g regions f v hr hs
  simp only [budget,n_pack,m_pack,s_pack] at h
  exact h.trans (bound_mono nv ne hc)

/-- The root approximation theorem with actual LP-free preprocessing
and actual packed compression. The two remaining computational premises
are explicit: certified Frank–Tardos compression and the exact discounted
optimizer. No primal LP algorithm appears in this composition. -/
theorem uniform_lpFree {F : FTInput → Weights} {solve : Params → Result}
    (hF : FTCorrect F) (tF : ComputableInPolyTime F ftInputEnc weightsEnc)
    (hS : RuntimeLPFree.OptimizerCorrect solve) (tS : ComputableInPolyTime solve paramsEnc resultEnc) :
    ComputableInPolyTime (RuntimeLPFree.run (run (reduce F) solve)) RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      ∀ (p : RuntimeLPFree.Input) (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
        RuntimePipeline.Correct p h (RuntimeLPFree.run (run (reduce F) solve) p) (3/2) :=
  RuntimeLPFree.uniform_three_halves (lpFreeCorrect hF hS) (run_time tF tS)

#print axioms compressed_tape_bound
#print axioms uniform_lpFree
end PCTSP.RuntimeStrong
