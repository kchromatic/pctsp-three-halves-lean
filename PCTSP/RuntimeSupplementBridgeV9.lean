module

public import PCTSP.RuntimeSupplementV9
public import PCTSP.RuntimeCopiesBridgeV9

@[expose] public section

namespace PCTSP.RuntimeSupplement
open Finset WTAP.Frontier.Flow RuntimeGraphOps
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V E : Type} [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E]
variable {n m : ℕ} (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)
variable (ls : List RuntimeScan.Merge) (K T : Finset V) (B : Finset E) (y : V → ℚ)

def pack : Input := ((netPack g v k,ls),((mask v K,mask k B,mask v T),values v y))

def decodePick (t : ℚ) : Finset E := RuntimeOddCut.unmask k (pick (pack g v k ls K T B y) t)

theorem marks_spec (t : ℚ) :
    marks (pack g v k ls K T B y) t = mask v (First.marks K y t) := by
  unfold marks pack
  rw [mask_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨w,rfl⟩ := v.surjective i
  rw [mask_get,values_get]
  simp [First.marks]

theorem piece_spec (e : E) (tw : ℚ × ℚ) :
    piece (pack g v k ls K T B y) (k e).val tw = tw.2 * (if e ∈ decodePick g v k ls K T B y tw.1 then 1 else 0) := by
  simp [piece,decodePick,RuntimeOddCut.unmask]

theorem value_spec (e : E) :
    value (pack g v k ls K T B y) (k e).val = ExecutableSupplementV7.supplement y (decodePick g v k ls K T B y) e := by
  unfold value
  have h : ((RuntimeInputV9.thresholdPairs (values v y)).map (piece (pack g v k ls K T B y) (k e).val)).sum =
      ((RuntimeInputV9.thresholdPairs (values v y)).map fun p => p.2 * (if e ∈ decodePick g v k ls K T B y p.1 then 1 else 0)).sum := by
    congr 1
    exact List.map_congr_left (fun tw _ => piece_spec g v k ls K T B y e tw)
  change ((RuntimeInputV9.thresholdPairs (values v y)).map _).sum = _
  rw [h]
  rw [show values v y = (RuntimeCopies.vs v).map y from by simp [values,RuntimeActiveData.costList,RuntimeCopies.vs,List.map_ofFn,Function.comp_def]]
  rw [RuntimeInputV9.thresholdPairs_sum y _ (RuntimeCopies.vs_complete v) (fun t => if e ∈ decodePick g v k ls K T B y t then 1 else 0)]
  simp [ExecutableSupplementV7.supplement,First.mix]

theorem supplement_spec :
    supplement (pack g v k ls K T B y) = values k (ExecutableSupplementV7.supplement y (decodePick g v k ls K T B y)) := by
  unfold supplement
  change (List.range (netPack g v k).2.length).map _ = _
  rw [netPack_length]
  unfold values
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  simpa only [Equiv.symm_apply_apply] using value_spec g v k ls K T B y e

section Budget
variable {r : V} {c x : E → ℚ} {β : V → ℚ}
variable (a : First.Trace g r c β K T B)

/-- The machine-generated parity set supplies the exact copies certificate
once the mask rescan has been linked to the retained growth history. -/
theorem pick_valid (t : ℚ) (f : First.Rescan g a.fam K (First.marks K y t) B)
    (hf : maskAnd (mask k B) (RuntimeScan.scan ((netPack g v k,ls),mask v (First.marks K y t))).2.1 = mask k f.F) :
    ∃ p : First.Copies a (First.marks K y t), p.I = decodePick g v k ls K T B y t := by
  obtain ⟨I,hI,hi,hp⟩ := RuntimeCopies.copies_valid g v k f.F (First.marks K y t) T
    (fun w hw => f.reach w (a.terminals hw))
  have he : pick (pack g v k ls K T B y) t = mask k I := by
    unfold pick
    rw [marks_spec]
    change RuntimeCopies.copies (((netPack g v k,maskAnd (mask k B) (RuntimeScan.scan ((netPack g v k,ls),mask v (First.marks K y t))).2.1),mask v (First.marks K y t)),mask v T) = _
    rw [hf]
    exact hi
  let p : First.Copies a (First.marks K y t) := ⟨I,f.head,Subset.trans hI f.sub,
    fun e he => f.ends e (hI he),fun C hC => le_trans (First.enter_mono hI) (f.one C hC),
    fun C hC h => Nat.eq_zero_of_le_zero (le_trans (First.enter_mono hI) (f.zero C hC h).le),hp⟩
  refine ⟨p,?_⟩
  change I = RuntimeOddCut.unmask k (pick (pack g v k ls K T B y) t)
  rw [he]
  ext e
  simp only [RuntimeOddCut.unmask,mem_filter,mem_univ,true_and]
  rw [mask_get]
  simp

/-- Approximation-analysis comparator for the *actual* encoded supplement.
The only hypothesis about its discrete implementation is the retained
history rescan certificate; parity paths, toggles, and the threshold sum
are all computed and verified. -/
theorem valid (hx : ∀ e, 0 ≤ x e) (hy0 : ∀ w, 0 ≤ y w) (hy1 : ∀ w, y w ≤ 1) (hyr : y r = 1)
    (hcut : ∀ S : Finset V, r ∉ S → ∀ w ∈ S, 2 * y w ≤ mass x (g.cut S))
    (hscan : ∀ t ∈ ExecutableSupplementV7.thresholdSet y,
      ∃ f : First.Rescan g a.fam K (First.marks K y t) B,
        maskAnd (mask k B) (RuntimeScan.scan ((netPack g v k,ls),mask v (First.marks K y t))).2.1 = mask k f.F) :
    let u := fun e => (supplement (pack g v k ls K T B y)).getD (k e).val 0
    (∀ e, 0 ≤ u e) ∧ (∀ e ∉ B, u e = 0) ∧
      (∀ S : Finset V, r ∉ S → oddCut T S → 1 ≤ mass (fun e => x e / 2 + u e) (g.cut S)) ∧
      (∑ e ∈ B, c e) + cost c u ≤ cost c x +
        ∑ w, if w ∈ K then 4 * (1 - y w) * β w else -(2 * y w * β w) := by
  have hu : (fun e => (supplement (pack g v k ls K T B y)).getD (k e).val 0) =
      ExecutableSupplementV7.supplement y (decodePick g v k ls K T B y) := by
    funext e
    rw [supplement_spec,values_get]
  have hue (e : E) := congrFun hu e
  dsimp only
  simp only [hue]
  apply ExecutableSupplementV7.supplement_spec a hx hy0 hy1 hyr hcut (decodePick g v k ls K T B y)
  intro t ht
  obtain ⟨f,hf⟩ := hscan t ht
  exact pick_valid g v k ls K T B y a t f hf

#print axioms valid
end Budget
end PCTSP.RuntimeSupplement
