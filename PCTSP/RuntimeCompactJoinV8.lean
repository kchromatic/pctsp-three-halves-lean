module

public import PCTSP.RuntimeJoinInputSpecV8
public import PCTSP.CompactDirectionV7

@[expose] public section

/-! Compact graph front end for the fully executable rational join on raw
tapes. Vertex relabelling is independent of the mathematical graph's
DecidableEq implementation; no ambient powerset of vertices is evaluated. -/
namespace PCTSP.RuntimeCompactJoin
open Finset Model WTAP.Frontier.Flow
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {n m : ℕ}

def reindex (g : Graph V E) (v : V ≃ Fin n) : Graph (Fin n) E :=
  ⟨v ∘ g.a, v ∘ g.b⟩

omit [Fintype V] [DecidableEq E] in
theorem cut_reindex (g : Graph V E) (v : V ≃ Fin n) (S : Finset V) :
    (reindex g v).cut (S.map v.toEmbedding) = g.cut S := by
  ext e
  simp [Graph.cut,reindex,Function.comp_apply]

omit [Fintype V] [DecidableEq E] [Fintype E] in
theorem inter_map (v : V ≃ Fin n) (T S : Finset V) :
    (T.map v.toEmbedding ∩ S.map v.toEmbedding).card = (T ∩ S).card := by
  rw [← Finset.map_inter,card_map]

omit [Fintype V] [DecidableEq E] in
theorem feas_reindex (g : Graph V E) (T : Finset V) (v : V ≃ Fin n) (z : E → ℚ)
    (hz : EJ.Feas g T z) : EJ.Feas (reindex g v) (T.map v.toEmbedding) z := by
  refine ⟨hz.1,?_⟩
  intro S hs
  have he : (S.map v.symm.toEmbedding).map v.toEmbedding = S := by
    ext x; simp
  rw [← he,cut_reindex]
  apply hz.2
  rw [← he,oddCut,inter_map] at hs
  exact hs

omit [Fintype V] in
theorem join_reindex (g : Graph V E) (T : Finset V) (v : V ≃ Fin n) (J : Finset E)
    (hj : Join (reindex g v) (T.map v.toEmbedding) J) : Join g T J := by
  intro S
  simpa only [inter_map,cut_reindex] using hj (S.map v.toEmbedding)

omit [DecidableEq E] in
theorem feas_even (g : Graph V E) (T : Finset V) (z : E → ℚ) (hz : EJ.Feas g T z) :
    Even T.card := by
  by_contra he
  have ho : oddCut T univ := by simpa [oddCut] using Nat.not_even_iff_odd.mp he
  have hc := hz.2 univ ho
  simp [Graph.cut,mass] at hc
  norm_num at hc

omit [Fintype V] [DecidableEq E] [Fintype E] in
/-- Raw input tape, computable without any parity proof or vertex order. -/
def input (g : Graph V E) (T : Finset V) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (c z : E → ℚ) : RuntimeJoinInput.Input :=
  (( (n,List.ofFn fun i => (((v (g.a (k.symm i))).val,(v (g.b (k.symm i))).val),0)),
      mask v T),(RuntimeActiveData.costList k c,RuntimeActiveData.costList k z))

omit [Fintype V] [DecidableEq E] [Fintype E] in
theorem input_reindex (g : Graph V E) (T : Finset V) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (h : Even (T.map v.toEmbedding).card) (c z : E → ℚ) :
    input g T v k c z =
      RuntimeJoinInput.packed (reindex g v) (T.map v.toEmbedding) h (Equiv.refl _) k c z := by
  simp [input,RuntimeJoinInput.packed,RuntimeOddCut.asWTAP,encode,reindex,mask]

def unmask (k : E ≃ Fin m) (bits : List Bool) : Finset E :=
  univ.filter (fun e => bits.getD (k e).val false)

omit [DecidableEq V] [Fintype V] in
@[simp] theorem unmask_mask (k : E ≃ Fin m) (J : Finset E) :
    unmask k (mask k J) = J := by
  ext e
  simp only [unmask,mem_filter,mem_univ,true_and]
  rw [mask_get]
  simp

/-- End-to-end join correctness for arbitrary vertex labels. The actual
machine implementation acts only on its raw numeric tape. -/
theorem pick_spec (K : RuntimeJoinInput.KBound) (g : Graph V E) (T : Finset V)
    (v : V ≃ Fin n) (k : E ≃ Fin m) (c z : E → ℚ)
    (hc : ∀ e, 0 ≤ c e) (hz : EJ.Feas g T z) :
    Join g T (unmask k (RuntimeJoinInput.join K (input g T v k c z))) ∧
      cost c (ind (unmask k (RuntimeJoinInput.join K (input g T v k c z)))) ≤ cost c z := by
  have ht : Even (T.map v.toEmbedding).card := by simpa using feas_even g T z hz
  obtain ⟨J,h,hj,hc'⟩ := RuntimeJoinInput.join_spec
    (reindex g v) (T.map v.toEmbedding) ht (Equiv.refl _) k K c z hc (feas_reindex g T v z hz)
  rw [input_reindex g T v k ht,h,unmask_mask]
  exact ⟨join_reindex g T v J hj,hc'⟩

abbrev AuxV (B : Finset (Finset V)) := ↥(CompactTwins.livePorts B)
abbrev AuxE (B : Finset (Finset V)) := ↥(CompactTwins.liveEdges (E := E) B)

/-- Compute the surcharge using exactly the live edges; contracted loops
may vanish, so the actual split objective, not the original cost, is used. -/
def toll (g : Graph V E) (B : Finset (Finset V)) (z c : E → ℚ) : ℚ :=
  cost (fun e : AuxE (E:=E) B => Twins.base (Finset V) c e.val)
    (CompactTwins.splitVector g B z) + 1

theorem toll_spec (g : Graph V E) (B : Finset (Finset V)) (z c : E → ℚ) :
    toll g B z c = cost (Twins.base (Finset V) c)
      (Twins.split (TwinStep.contract g B) B z) + 1 := by
  unfold toll CompactTwins.splitVector
  rw [Compact.cost_restrict _ _ (CompactTwins.split_supported g B z)]

/-- Avoid even evaluating ambient cut membership: only the endpoints and
the two ports of each actual block are inspected. -/
def fastMarked (g : Graph V E) (B : Finset (Finset V)) (z c : E → ℚ)
    (e : AuxE (E:=E) B) : ℚ :=
  let h := Twins.graph (TwinStep.contract g B) B
  Twins.base (Finset V) c e.val +
    ∑ p ∈ B ×ˢ (univ : Finset Bool),
      if (h.a e.val = p ∧ h.b e.val ≠ p) ∨ (h.b e.val = p ∧ h.a e.val ≠ p)
      then toll g B z c else 0

theorem fastMarked_spec (g : Graph V E) (B : Finset (Finset V)) (z c : E → ℚ) :
    fastMarked g B z c = CompactTwins.markedCost g B z c := by
  funext e
  simp [fastMarked,CompactTwins.markedCost,Twins.splitMarked,Twins.marked,Graph.cut,toll_spec]

def compactInput (g : Graph V E) (B : Finset (Finset V)) (Y : Finset V)
    (v : AuxV B ≃ Fin n) (k : AuxE (E:=E) B ≃ Fin m) (z c : E → ℚ) :
    RuntimeJoinInput.Input :=
  input (CompactTwins.graph g B) (Compact.terminals (CompactTwins.livePorts B)
    (Twins.terms (TwinStep.tags Y) B)) v k (fastMarked g B z c) (CompactTwins.splitVector g B z)

/-- The compact linear rule invokes the verified rational raw join. -/
def rawPick (g : Graph V E) (K : RuntimeJoinInput.KBound)
    (nv ne : Finset (Finset V) → ℕ)
    (vl : ∀ B, AuxV B ≃ Fin (nv B))
    (el : ∀ B, AuxE (E:=E) B ≃ Fin (ne B))
    (B : Finset (Finset V)) (Y : Finset V) (z c : E → ℚ) : Finset (AuxE (E:=E) B) :=
  unmask (el B) (RuntimeJoinInput.join K (compactInput g B Y (vl B) (el B) z c))

theorem rawPick_spec (g : Graph V E) (K : RuntimeJoinInput.KBound)
    (nv ne : Finset (Finset V) → ℕ)
    (vl : ∀ B, AuxV B ≃ Fin (nv B))
    (el : ∀ B, AuxE (E:=E) B ≃ Fin (ne B)) :
    CompactTwins.LinearRule g (rawPick g K nv ne vl el) := by
  intro B Y z c hb ht hz hcap hc
  have hn := CompactTwins.markedCost_nonneg g B Y z c hb ht hz hcap hc
  have hf := CompactTwins.capped_fractional g B Y z hb ht hz hcap
  have hs := pick_spec K (CompactTwins.graph g B) (Compact.terminals (CompactTwins.livePorts B)
    (Twins.terms (TwinStep.tags Y) B)) (vl B) (el B)
    (fastMarked g B z c) (CompactTwins.splitVector g B z)
    (by rw [fastMarked_spec]; exact hn) hf
  unfold rawPick compactInput
  rw [fastMarked_spec] at hs ⊢
  exact hs

/-- Encoding dimensions use only live labels, not arbitrary subsets. -/
theorem dimensions (B : Finset (Finset V)) (v : AuxV B ≃ Fin n)
    (k : AuxE (E:=E) B ≃ Fin m) :
    n ≤ Fintype.card V + 2*B.card ∧ m = 4*Fintype.card E + B.card := by
  have hv := (Fintype.card_congr v).trans (Fintype.card_fin n)
  have hk := (Fintype.card_congr k).trans (Fintype.card_fin m)
  rw [← hv,← hk]
  exact CompactTwins.compact_size B

#print axioms rawPick_spec
end PCTSP.RuntimeCompactJoin
