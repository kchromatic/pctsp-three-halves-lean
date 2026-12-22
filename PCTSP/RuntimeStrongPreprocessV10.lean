module

public import PCTSP.RuntimeStrongScanV10
public import PCTSP.RuntimeLPFreeV10
public import PCTSP.RuntimePreprocessSpecV9

@[expose] public section

/-! Arithmetic-count replay of the actual LP-free preparation, for any
nonnegative first budget. The proof does not obtain a primal LP point. -/
namespace PCTSP.RuntimePreprocess.Counted
open ExecutableGrowthV8.Counted
open Finset Growth Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut RuntimeGraphOps
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000


def firstPruneW (p : Input) (s : GrowthState) : Work (Mask × Mask) :=
  RuntimeRootPrune.Counted.pruneW (((RuntimeInputV9.rawNet p,RuntimeInputV9.rootMask p),frozen s),
    (fullMask (RuntimeInputV9.n p),forestMask (RuntimeInputV9.rawNet p) s))

theorem firstPruneW_spec (p : Input) (s : GrowthState) :
    (firstPruneW p s).val = firstPrune p s ∧
      (firstPruneW p s).steps ≤ RuntimeInputV9.n p*(6*(frozen s).length+4) := by
  exact RuntimeRootPrune.Counted.pruneW_spec _

def reducedW (p : GrowthInput) (s : GrowthState) : Work (List ℚ) :=
  mapRows (fun i =>
    let w := RuntimeGrowthTape.Counted.loadW (p,s) i
    ⟨p.2.1.getD i 0-w.val,w.steps+1⟩) (List.range (RuntimeGrowthTape.m p))

theorem reducedW_spec (p : GrowthInput) (s : GrowthState) :
    (reducedW p s).val = reduced p s ∧
      (reducedW p s).steps ≤ RuntimeGrowthTape.m p*(2*(RuntimeGrowthTape.rows s).length+2) := by
  constructor
  · simp [reducedW,reduced,mapRows_val]
  · have hh := mapRows_bound (fun i =>
      let w := RuntimeGrowthTape.Counted.loadW (p,s) i
      ⟨p.2.1.getD i 0-w.val,w.steps+1⟩) (List.range (RuntimeGrowthTape.m p))
      (2*(RuntimeGrowthTape.rows s).length+1) (by
        intro i hi
        exact Nat.add_le_add_right (RuntimeGrowthTape.Counted.loadW_bound (p,s) i) 1)
    simpa [reducedW,Nat.add_assoc] using hh

def prepareW (a : RuntimeLPFree.Budgeted) : Work RuntimeLPFree.Prepared :=
  let p := a.1
  let β := a.2
  let g := RuntimeInputV9.rawNet p
  let s1 := RuntimeGrowthTape.Counted.fullW (firstInput p β)
  let KB := firstPruneW p s1.val
  let K := KB.val.1
  let B := KB.val.2
  let T := terminals g K B
  let p2 := secondInput p K
  let s2 := RuntimeGrowthTape.Counted.fullW p2
  let l := reducedW p2 s2.val
  let aux := (T,(forestMask g s2.val,(l.val,durations s2.val)))
  let extra : PostData := (((g,RuntimeInputV9.root p),
    (RuntimeGrowthTape.log s2.val,(frozen s2.val,parts s2.val))),(K,B))
  ⟨((aux,(g,regions s2.val)),extra),
    s1.steps+KB.steps+s2.steps+l.steps⟩

/-- This counts both native growths, the native first pruning, and all
reduced-cost evaluations. The remaining preparations are fixed mask and
row scans, independently of numeric weights. -/
def prepareCap (n m : ℕ) :=
  2*((2*n+1)*RuntimeGrowthTape.Counted.stepCap n m (2*n) (2*n))+
  n*(6*(2*n)+4)+m*(2*(2*n)+2)

variable (p : Input) (h : RuntimeInputV9.Valid p)
local notation "N" => RuntimeInputV9.n p
local notation "M" => RuntimeInputV9.m p
local notation "v" => Equiv.refl (Fin N)
local notation "e" => Equiv.refl (Fin M)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "c" => RuntimeInputV9.typedCost p
local notation "π" => RuntimeInputV9.typedPrize p

theorem prepareW_spec (β : Fin N → ℚ) (hb : ∀ a, 0 ≤ β a) (conn : Connected g) :
    (prepareW (p,List.ofFn β)).val = RuntimeLPFree.prepare (p,List.ofFn β) ∧
    (prepareW (p,List.ofFn β)).steps ≤ prepareCap N M := by
  let p1 := firstInput p (List.ofFn β)
  let s1 := RuntimeGrowthTape.Counted.fullW p1
  let KB := firstPruneW p s1.val
  let p2 := secondInput p KB.val.1
  let s2 := RuntimeGrowthTape.Counted.fullW p2
  have hp1 : p1 = RuntimeGrowthTape.packInput v e g {r} true c β := firstInput_pack p h β
  have hc := RuntimeInputV9.typedCost_nonneg p h
  have hβ : ∀ a, 0 ≤ π a/4 := fun a => div_nonneg (RuntimeInputV9.typedPrize_nonneg p h a) (by norm_num)
  have hbase : ({r} : Finset (Fin N)).Nonempty := singleton_nonempty _
  have hs1 : s1.val = RuntimeGrowthTape.full p1 ∧
      s1.steps ≤ (2*N+1)*RuntimeGrowthTape.Counted.stepCap N M (2*N) (2*N) := by
    unfold s1; rw [hp1]
    exact RuntimeGrowthTape.Counted.fullW_spec v e conn hbase hc hb
  obtain ⟨q,d,hd,hs⟩ := RuntimeGrowthTape.full_refine (flag:=true) v e conn hbase hc hb
  have hraw : RuntimeGrowthTape.full p1 = q.encode v e true := by rw [hp1]; exact hs
  obtain ⟨K,B,hpr,hcert,_⟩ := firstPrune_correct v e q.u.run d q.rs
      (q.ls.map (RuntimeScan.packMerge v e)) true
      q.fam hd.2.2.2 hd.2.1 hd.1 (q.log_edge_iff v e)
  have hKB : KB.val = (mask v K,mask e B) := by
    unfold KB
    rw [(firstPruneW_spec p s1.val).1,hs1.1,hraw,firstPrune_input_eq p h]
    exact hpr
  have hK : K.Nonempty := ⟨r,hcert.marks (mem_singleton_self _)⟩
  have hp2 : p2 = RuntimeGrowthTape.packInput v e g K false c (fun a => π a/4) := by
    unfold p2
    rw [hKB]
    exact secondInput_pack p h K
  have hs2 : s2.val = RuntimeGrowthTape.full p2 ∧
      s2.steps ≤ (2*N+1)*RuntimeGrowthTape.Counted.stepCap N M (2*N) (2*N) := by
    unfold s2; rw [hp2]
    exact RuntimeGrowthTape.Counted.fullW_spec v e conn hK hc hβ
  have hfrozen : (frozen s1.val).length ≤ 2*N := by
    rw [hs1.1,hp1]
    exact (growthOutput_shape v e conn hbase hc hb).1
  have hpr : KB.steps ≤ N*(6*(2*N)+4) :=
    ((firstPruneW_spec p s1.val).2).trans (Nat.mul_le_mul_left _ (by omega))
  have hrows : (RuntimeGrowthTape.rows s2.val).length ≤ 2*N := by
    rw [hs2.1,hp2,← RuntimeGrowthTape.fullUnguarded_eq v e conn hK hc hβ]
    exact (RuntimeGrowthTape.unguarded_prefix_bounds (flag:=false) v e conn hK hc hβ _).2.1
  have hm : RuntimeGrowthTape.m p2 = M := by rw [hp2,RuntimeGrowthTape.m_packInput]
  have hl := (reducedW_spec p2 s2.val).2
  rw [hm] at hl
  have hl' : (reducedW p2 s2.val).steps ≤ M*(2*(2*N)+2) :=
    hl.trans (Nat.mul_le_mul_left _ (by omega))
  constructor
  · let net := RuntimeInputV9.rawNet p
    have hk : KB.val = firstPrune p (RuntimeGrowthTape.full p1) := by
      unfold KB; rw [(firstPruneW_spec p s1.val).1,hs1.1]
    change
      (((terminals net KB.val.1 KB.val.2,(forestMask net s2.val,((reducedW p2 s2.val).val,durations s2.val))),
        (net,regions s2.val)),
        (((net,RuntimeInputV9.root p),(RuntimeGrowthTape.log s2.val,(frozen s2.val,parts s2.val))),KB.val))
      = RuntimeLPFree.prepare (p,List.ofFn β)
    rw [(reducedW_spec p2 s2.val).1,hs2.1]
    unfold p2
    rw [hk]
    rfl
  · change s1.steps+KB.steps+s2.steps+(reducedW p2 s2.val).steps ≤ _
    unfold prepareCap
    omega

#print axioms prepareW_spec
end PCTSP.RuntimePreprocess.Counted
