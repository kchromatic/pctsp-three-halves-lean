module

public import PCTSP.RoutingUpdateV13

@[expose] public section

/-! Bit budgets for complete tables. The guards in the machine evaluator
are proved inactive on all packed calls, including the initial table. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

def cityBits (N : ℕ) := N*(2*N+1)
def pairBits (N w : ℕ) := w*(2*(2*N+1+N)+1)
def rowBits (N w : ℕ) := 2*(2*cityBits N+1+pairBits N w)+1+w*(2*cityBits N+1)
def budget (w : ℕ) (p : Args) := (indices w p.1 p.2).length * (2*rowBits p.1.1 w+1)

theorem city_size (l : List (Fin N)) (hl : l.length ≤ N) :
    (citiesEnc (l.map Fin.val)).length ≤ cityBits N := by
  refine (length_encList_le encUnary _ (b := N) ?_).trans ?_
  · intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    simp [encUnary_apply]
  · rw [List.length_map]; exact Nat.mul_le_mul_right _ hl

theorem flag_size (A : Finset (Fin N)) : (citiesEnc (flag A)).length ≤ cityBits N :=
  city_size _ (List.length_filter_le _ _ |>.trans (by simp))

theorem pairs_size (hl : ps.length ≤ w) :
    (encEs (demands ps)).length ≤ pairBits N w := by
  refine (length_encList_le encE _ (b := 2*N+1+N) ?_).trans ?_
  · intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    simp only [encE,length_encProd,edge,encUnary_apply,List.length_replicate]
    have := y.1.isLt
    have := y.2.isLt
    omega
  · rw [demands,List.length_map]; exact Nat.mul_le_mul_right _ hl

theorem blocks_size (a : Answer ps) (hl : ps.length ≤ w) :
    (encB (out (compact a))).length ≤ w*(2*cityBits N+1) := by
  refine (length_encList_le citiesEnc _ (b := cityBits N) ?_).trans ?_
  · intro l h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    apply city_size
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup t)]
    simpa using Finset.card_le_univ t.dedup.toFinset
  · rw [out_len]; exact Nat.mul_le_mul_right _ hl

theorem table_size (L : Rows (Fin N)) :
    (tabEnc ((table (keys (List.finRange N) d s w) (fun D ps => compact (L D ps))).map row)).length
      ≤ budget w (pack d π ps,s.val) := by
  unfold budget
  simp only [indices_pack,List.length_map]
  refine (length_encList_le rowEnc _ (b := rowBits N w) ?_).trans ?_
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    have hl := width_keys hr
    simp only [rowEnc,length_encProd,row,index,keyEnc,rowBits]
    have := flag_size r.1
    have := pairs_size hl
    have := blocks_size (L r.1 r.2) hl
    omega
  · simp [table,pack]

theorem rounds_size (i : ℕ) :
    (tabEnc ((rounds (List.finRange N) d s w S π i).map row)).length ≤
      budget w (pack d π ps,s.val) := by
  cases i with
  | zero => exact table_size (fun D => S (restrictTo π D))
  | succ i => exact table_size (update (List.finRange N) d s w S π
      (rounds (List.finRange N) d s w S π i))

theorem budget_time (w : ℕ) : ComputableInPolyTime (budget w) argsEnc encUnary := by
  let n := (id' (encIn := argsEnc)).fst'.fst'
  let c (a : ℕ) := const (encIn := argsEnc) (encOut := encUnary) a
  let twice (f : Args → ℕ) (hf : ComputableInPolyTime f argsEnc encUnary) :=
    unary_add' (unary_mul' (c 2) hf) (c 1)
  let a := unary_mul' n (twice _ n)
  let b := unary_mul' (c w) (twice _ (unary_add' (twice _ n) n))
  let r := unary_add' (twice _ (unary_add' (twice _ a) b)) (unary_mul' (c w) (twice _ a))
  exact unary_mul' (length_list' (indices_time w)) (twice _ r)

end PCTSP.RoutingReduction.Tape
