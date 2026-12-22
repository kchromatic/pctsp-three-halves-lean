module

public import Mathlib.Data.List.GetD
public import Uniform.Frontier.RealDecompKernel

@[expose] public section

/-! Native signed active-row kernel computation, reusing WTAP's actual
CSLib/Bareiss implementation. Unlike the WTAP path-row adapter, this
adapter retains signs. Row and column labels are concrete list indices. -/
namespace PCTSP.RuntimeKernel
open Turing.MultiTapeTM ComputableInPolyTime Cslib.LinearAlgebra
open scoped Cslib.LinearAlgebra.RatTable

abbrev Input := ℕ × List (List ℤ)
abbrev inputEnc := encProd encUnary (encList (encList encIntBin))
abbrev outputEnc := encList encIntBin

def table (p : Input) : RatTable :=
  ⟨p.2.length,p.1,p.2.map fun (row : List ℤ) => row.map fun (t : ℤ) => (t : ℚ)⟩

def tangent (p : Input) : List ℤ :=
  (List.range p.1).map fun i => (WTAP.Frontier.Active.kernel (table p)).getD i 0

theorem table_time : ComputableInPolyTime table inputEnc RatTable.enc := by
  unfold inputEnc
  polytime [table]

theorem tangent_time : ComputableInPolyTime tangent inputEnc outputEnc := by
  exact listTabulate (g := fun (z : Input) i =>
    (WTAP.Frontier.Active.kernel (table z)).getD i 0) (fst _ _)
      (listGetDWithInput ((WTAP.Frontier.Active.kernel_time.comp table_time).comp (fst _ _))
        (snd _ _) 0)

theorem table_entry (p : Input) (i : Fin p.2.length) (j : Fin p.1) :
    (table p).entry i.val j.val = ((p.2[i.val].getD j.val 0 : ℤ) : ℚ) := by
  unfold table Cslib.RowTable.entry
  rw [List.getD_eq_getElem (p.2.map fun (row : List ℤ) => row.map fun (t : ℤ) => (t : ℚ)) [] (by simp)]
  simp only [List.getElem_map]
  rw [show (0:ℚ) = ((0:ℤ):ℚ) from rfl, List.getD_map]

theorem tangent_length (p : Input) : (tangent p).length = p.1 := by simp [tangent]

theorem tangent_get (p : Input) (j : Fin p.1) :
    (tangent p).getD j.val 0 = WTAP.Frontier.Active.vector (table p) j := by
  simp [tangent,WTAP.Frontier.Active.vector,j.isLt]

theorem tangent_spec (p : Input) (h : p.2.length < p.1) :
    (∃ j : Fin p.1, (tangent p).getD j.val 0 ≠ 0) ∧
    ∀ i : Fin p.2.length, ∑ j : Fin p.1,
      (p.2[i.val].getD j.val 0) * (tangent p).getD j.val 0 = 0 := by
  obtain ⟨hn,hz⟩ := WTAP.Frontier.Active.kernel_spec (table p) h
  refine ⟨?_,?_⟩
  · obtain ⟨j,hj⟩ := hn
    change Fin p.1 at j
    exact ⟨j,by rw [tangent_get]; exact hj⟩
  · intro i
    apply Int.cast_injective (α := ℚ)
    have hh := hz i
    change ∑ j : Fin p.1,
      (table p).entry i.val j.val * (WTAP.Frontier.Active.vector (table p) j : ℚ) = 0 at hh
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_zero,table_entry,← tangent_get] using hh

/-- Conservative encoding bound for a sign matrix with at most m rows,
m columns and coefficients in {-1,0,1}. It does not depend on the
current point, denominator, or costs. -/
def matrixBits (m : ℕ) : ℕ :=
  2*m+1+(2*m+1+m*(2*(m*(2*8+1))+1))

theorem table_bits (p : Input) (hrows : p.2.length ≤ p.1)
    (hlen : ∀ row ∈ p.2, row.length = p.1)
    (hcoeff : ∀ row ∈ p.2, ∀ e ∈ row, e.natAbs ≤ 1) :
    (RatTable.enc (table p)).length ≤ matrixBits p.1 := by
  have wf : (table p).WellFormed := by
    refine ⟨by simp [table],?_⟩
    intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    simpa [table] using hlen r hr
  have small : ∀ i < (table p).numRows, ∀ j < (table p).numCols,
      (encRat ((table p).entry i j)).length ≤ 8 := by
    intro i hi j hj
    change i < p.2.length at hi
    change j < p.1 at hj
    rw [table_entry p ⟨i,hi⟩ ⟨j,hj⟩]
    have hmem : p.2[i] ∈ p.2 := List.getElem_mem _
    have hj' : j < (p.2[i]).length := by rw [hlen _ hmem]; exact hj
    have hc : ((p.2[i]).getD j 0).natAbs ≤ 1 := by
      exact hcoeff _ hmem _ (by rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem _)
    rw [length_encRat,Rat.num_intCast,Rat.den_intCast]
    change 2 * (p.2[i].getD j 0).natAbs.size + Nat.size 1 + 3 ≤ 8
    have hsize := (Nat.size_le_self _).trans hc
    have he : Nat.size 1 = 1 := by decide
    omega
  refine (RatTable.length_enc_le wf small).trans ?_
  simp only [table,matrixBits]
  gcongr

def width (K : WTAP.Frontier.Active.KernelBound) (m : ℕ) :=
  WTAP.Frontier.Active.width K (matrixBits m)

theorem tangent_bounded (K : WTAP.Frontier.Active.KernelBound) (p : Input)
    (hrows : p.2.length ≤ p.1)
    (hlen : ∀ row ∈ p.2, row.length = p.1)
    (hcoeff : ∀ row ∈ p.2, ∀ e ∈ row, e.natAbs ≤ 1) (j : Fin p.1) :
    ((tangent p).getD j.val 0).natAbs ≤ 2^width K p.1 := by
  rw [tangent_get]
  exact WTAP.Frontier.Active.vector_bound K (table p) (table_bits p hrows hlen hcoeff) j

#print axioms tangent_time
#print axioms tangent_spec
#print axioms tangent_bounded
end PCTSP.RuntimeKernel
