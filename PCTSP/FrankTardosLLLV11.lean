module

public import PCTSP.FrankTardosDecodeV11
public import PCTSP.FrankTardosInterfaceV11
public import CslibFrontier.Algorithms.LatticeReduction.LLLPolyTime

@[expose] public section

namespace PCTSP.FrankTardos
open Finset Matrix Cslib Cslib.Algorithms.LatticeReduction Cslib.LinearAlgebra
set_option maxHeartbeats 1500000

/-- Total computation: read the first row of the encoded LLL output, and
orient it so that the denominator is positive. -/
def firstRow {d : ℕ} (L : ℤ) (t : ZVec d) : ZVec (d+1) :=
  fun j => (lllIntTable (RowTable.ofMatrix (basis L t))).entry 0 j.val

def find {d : ℕ} (N : ℕ) (r : ZVec d) : ℤ × ZVec d :=
  decode (D d N) (rounded N r) (firstRow (D d N) (rounded N r))

theorem firstRow_short {d N : ℕ} (hN : 0 < N) (t : ZVec d) :
    firstRow (D d N:ℤ) t ≠ 0 ∧
    (∀ i, (firstRow (D d N:ℤ) t i).natAbs ≤ Q d N) ∧
    ∃ q p, firstRow (D d N:ℤ) t = embed (D d N:ℤ) t q p := by
  let L : ℤ := D d N
  let M := basis L t
  have hL : 0 < L := by dsimp [L]; exact_mod_cast D_pos d hN
  have hdet : M.det ≠ 0 := by unfold M; rw [basis_det]; exact pow_ne_zero _ (ne_of_gt hL)
  obtain ⟨M',hM',_,_,hspan,hred,hli⟩ := lllIntTable_ofMatrix_spec M hdet
  let x := firstRow L t
  have he : x = M' 0 := by
    funext j
    unfold x firstRow
    change (lllIntTable (RowTable.ofMatrix M)).entry 0 j.val = M' 0 j
    rw [hM',RowTable.entry_ofMatrix_of_lt _ (by omega) j.isLt]
    rfl
  change x ≠ 0 ∧ (∀ i, (x i).natAbs ≤ Q d N) ∧ ∃ q p, x = embed (D d N:ℤ) t q p
  rw [he]
  exact reduced_short hN t M' hspan hred hli

theorem find_good {d N : ℕ} (hN : 0 < N) {r : ZVec d} (hr : r ≠ 0) :
    StepGood N (B d N) r (find N r) := by
  obtain ⟨hx0,hx,hmem⟩ := firstRow_short hN (rounded N r)
  exact decode_good hN hr _ hx0 hx hmem

def nativeCompress : RuntimeStrong.FTInput → RuntimeStrong.Weights := compressed (@find)

theorem nativeCompress_correct : RuntimeStrong.FTCorrect nativeCompress :=
  compressed_correct (fun r hN hr => find_good hN hr)

#print axioms nativeCompress_correct
#print axioms firstRow_short
#print axioms find_good
end PCTSP.FrankTardos
