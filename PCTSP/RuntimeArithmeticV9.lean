module

public import PCTSP.RuntimeInputV9
public import PCTSP.RuntimeGraphOpsV9
public import PCTSP.GrowthBits
public import PCTSP.TwoBudgets

@[expose] public section

namespace PCTSP.RuntimeInputV9
open Turing.MultiTapeTM ComputableInPolyTime
open WTAP.Frontier.Flow
open RuntimeGraphOps
open Finset Model

def vectorWidth (l : List ℚ) : ℕ := (ratListEnc l).length+1
theorem vectorWidth_time : ComputableInPolyTime vectorWidth ratListEnc encUnary := by
  have raw : ComputableInPolyTime (fun l => ratListEnc l) ratListEnc encBits := .of_eq fun _ => rfl
  exact unary_add' ((length encBool).comp raw) (const 1)
theorem vectorWidth_spec (l : List ℚ) (q : ℚ) (h : q ∈ l) :
    Growth.InputBits (vectorWidth l) q := by
  have hl := length_le_encList_of_mem encRat h
  have hpow : 2^(encRat q).length ≤ 2^vectorWidth l :=
    Nat.pow_le_pow_right (by decide) (hl.trans (Nat.le_succ _))
  exact ⟨(natAbs_num_lt_two_pow_length_encRat q).trans_le hpow,
    (den_lt_two_pow_length_encRat q).trans_le hpow⟩

theorem ratZip_ofFn {N : ℕ} (f : ℚ × ℚ → ℚ) (a b : Fin N → ℚ) :
    ratZip f (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => f (a i,b i)) := by
  unfold ratZip
  rw [List.length_ofFn,mapRange_eq_ofFn]
  congr 1
  funext i
  simp only [List.getD_ofFn]

def supplemented (x u : List ℚ) : List ℚ := ratZip (fun p => p.1/2+p.2) x u
theorem supplemented_time :
    ComputableInPolyTime (fun p : List ℚ × List ℚ => supplemented p.1 p.2)
      ratPairEnc ratListEnc :=
  ratZip_time _ (rat_add' (rat_div' (fst _ _) (const 2)) (snd _ _))
theorem supplemented_ofFn {N : ℕ} (x u : Fin N → ℚ) :
    supplemented (List.ofFn x) (List.ofFn u) = List.ofFn (fun i => x i/2+u i) :=
  ratZip_ofFn _ _ _
end PCTSP.RuntimeInputV9
